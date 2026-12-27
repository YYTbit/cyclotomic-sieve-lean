-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import Simultaneous

@[expose] public section
open Polynomial Finset
namespace YYTbit.PrimePower
open YYTbit.ResidueBarrier
noncomputable section
variable {p k : ℕ} [hp : Fact p.Prime]

abbrev C (p k : ℕ) := AdjoinRoot (cyclotomic (p^(k+1)) ℤ)
def ξ (p k : ℕ) : C p k := AdjoinRoot.root _

theorem pos (p k : ℕ) [h : Fact p.Prime] : 0 < p^(k+1) := pow_pos h.out.pos _

local instance dom (p k : ℕ) [Fact p.Prime] : IsDomain (C p k) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (pos p k)).prime

theorem primitive (p k : ℕ) [Fact p.Prime] : IsPrimitiveRoot (ξ p k) (p^(k+1)) := by
  let f := cyclotomic (p^(k+1)) ℤ
  have inj := AdjoinRoot.of.injective_of_degree_ne_zero
    (degree_cyclotomic_pos _ ℤ (pos p k)).ne'
  let : NeZero ((p^(k+1) : ℕ) : C p k) := ⟨by
    intro h
    have e : ((p^(k+1) : ℕ) : ℤ) = 0 := inj (by rw [map_natCast,map_zero]; exact h)
    exact (Nat.cast_ne_zero.mpr (pos p k).ne') e⟩
  apply isRoot_cyclotomic_iff.mp
  have h := AdjoinRoot.isRoot_root f
  unfold f at h
  rw [map_cyclotomic] at h
  exact h

def ρ (p k : ℕ) [Fact p.Prime] : C p k →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 (by
    rw [eval₂_one_cyclotomic_prime_pow,CharP.cast_eq_zero (ZMod p) p])

theorem onto (p k : ℕ) [Fact p.Prime] : Function.Surjective (ρ p k) := by
  intro a
  exact ⟨a.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

/-- The geometric-sum exceptional sequence, including its two initial values 0 and 1. -/
def geomPrefix (p k n : ℕ) (i : Fin n) : C p k := ∑ j ∈ range i.val, ξ p k ^ j

theorem prefix_clique {n : ℕ} (k : ℕ) (hn : n ≤ p) : UnitClique (geomPrefix p k n) := by
  have hζ := primitive p k
  have hp2 : 2 ≤ p^(k+1) := hp.out.two_le.trans (Nat.le_self_pow (by omega) _)
  have hpos : ∀ i j : Fin n, i < j → IsUnit (geomPrefix p k n j - geomPrefix p k n i) := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hd : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
    have hd' : j.val - i.val < p := by omega
    have hc : (j.val - i.val).Coprime (p^(k+1)) :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hd')).symm.pow_right _
    have hu := (hζ.geom_sum_isUnit hp2 hc)
    convert ((hζ.isUnit (pos p k).ne').pow i.val).mul hu using 1
    unfold geomPrefix
    rw [show j.val = i.val + (j.val-i.val) by omega,sum_range_add, add_sub_cancel_left]
    simp [pow_add,mul_sum]

  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hpos i j h
  · simpa only [neg_sub] using (hpos j i h).neg

/-- Over a field of size p the cyclotomic coordinate reduces to 1. -/
theorem factor_minimal {F : Type*} [Field F] [Fintype F] (φ : C p k →+* F)
    (he : Fintype.card F = p) : ∃ ψ : ZMod p →+* F, φ = ψ.comp (ρ p k) := by
  have hf (y : F) : y^p = y := he ▸ FiniteField.pow_card y
  have hh (y : F) (d : ℕ) : y^(p^d) = y := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,pow_mul,ih,hf]
  have hr : φ (ξ p k) = 1 := by
    rw [← hh (φ (ξ p k)) (k+1), ← map_pow, (primitive p k).pow_eq_one,map_one]
  have hc : (p : F) = 0 := by
    let f := cyclotomic (p^(k+1)) ℤ
    have h := AdjoinRoot.isRoot_root f
    unfold f at h
    rw [map_cyclotomic] at h
    have e : eval (φ (ξ p k)) (cyclotomic (p^(k+1)) F) = 0 := by
      rw [← map_cyclotomic _ φ, eval_map, eval₂_at_apply]
      exact (congrArg φ h).trans (map_zero φ)
    rw [hr,eval_one_cyclotomic_prime_pow] at e
    exact e
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hc
  let ψ := ZMod.castHom (dvd_refl p) F
  refine ⟨ψ,AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ?_⟩
  change φ (ξ p k) = ψ ((ρ p k) (AdjoinRoot.root _))
  unfold ρ
  rw [AdjoinRoot.lift_root,map_one,hr]

/-- The single congruence at 1 is decisive even for arbitrary finite systems of maximal ideals. -/
theorem global_iff {ι : Type*} [Fintype ι] {a : ι → C p k} (ha : UnitClique a) (z : C p k) :
    Admissible z a ↔ ρ p k z = 0 ∨ Fintype.card ι < p := by
  have hs := onto p k
  constructor
  · intro h
    simpa only [ZMod.card] using (fits_iff _ hs ha).mp (h.fits _ hs)
  · intro h
    rw [admissible_iff_minimal ha]
    intro M hm inst he
    let : Field (C p k ⧸ M) := Ideal.Quotient.field M
    have hi : Fintype.card ι ≤ p := by simpa only [ZMod.card] using clique_bound (ρ p k) ha
    have hq : p ≤ Fintype.card (C p k ⧸ M) := by
      simpa only [Fintype.card_fin] using
        clique_bound (Ideal.Quotient.mk M) (prefix_clique k (le_refl p))
    have hz := h.resolve_right (by omega)
    obtain ⟨ψ,hψ⟩ := factor_minimal (Ideal.Quotient.mk M) (by omega)
    rw [← Ideal.Quotient.eq_zero_iff_mem,hψ,RingHom.comp_apply,hz,map_zero]

def width (z : C p k) : ℕ := if ρ p k z = 0 then p else p-1

theorem optimal (z : C p k) :
    IsGreatest {n : ℕ | ∃ a : Fin n → C p k, UnitClique a ∧ Admissible z a} (width z) := by
  have hp' := hp.out.two_le
  constructor
  · have hn : width z ≤ p := by unfold width; split <;> omega
    refine ⟨geomPrefix p k (width z),prefix_clique k hn, (global_iff (prefix_clique k hn) z).mpr ?_⟩
    rw [Fintype.card_fin]
    unfold width
    split
    · exact Or.inl ‹_›
    · exact Or.inr (by omega)
  · rintro n ⟨a,ha,hg⟩
    have hi := clique_bound (ρ p k) ha
    have hu := (global_iff ha z).mp hg
    rw [Fintype.card_fin,ZMod.card] at hi
    rw [Fintype.card_fin] at hu
    unfold width
    split <;> grind

#print axioms global_iff
#print axioms optimal
end
end YYTbit.PrimePower
