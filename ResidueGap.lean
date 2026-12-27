-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import PrimePower

@[expose] public section
open Polynomial Finset
namespace YYTbit.PrimePower
open YYTbit.ResidueBarrier
noncomputable section
variable {p k : ℕ} [hp : Fact p.Prime]

/-- Every field image either factors through the ramified place or contains a root of full order. -/
theorem residue_dichotomy {F : Type*} [Field F] (φ : C p k →+* F) :
    (∃ ψ : ZMod p →+* F, φ = ψ.comp (ρ p k)) ∨ orderOf (φ (ξ p k)) = p^(k+1) := by
  let y := φ (ξ p k)
  have hu : y^(p^(k+1)) = 1 := by
    unfold y
    rw [← map_pow,(primitive p k).pow_eq_one,map_one]
  by_cases h : y^(p^k) = 1
  · left
    have hc : (p : F) = 0 := by
      have hr := AdjoinRoot.isRoot_root (cyclotomic (p^(k+1)) ℤ)
      rw [map_cyclotomic] at hr
      have e : eval y (cyclotomic (p^(k+1)) F) = 0 := by
        unfold y
        rw [← map_cyclotomic _ φ, eval_map, eval₂_at_apply]
        exact (congrArg φ hr).trans (map_zero φ)
      rw [cyclotomic_prime_pow_eq_geom_sum hp.out] at e
      simpa only [eval_finsetSum,eval_pow,eval_X,h,one_pow,Finset.sum_const,card_range,
        nsmul_eq_mul,mul_one] using e
    let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hc
    have hy : y = 1 := by
      apply (iterateFrobenius F p k).injective
      rw [map_one]
      exact h
    let ψ := ZMod.castHom (dvd_refl p) F
    refine ⟨ψ,AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ?_⟩
    change y = ψ ((ρ p k) (AdjoinRoot.root _))
    unfold ρ
    rw [AdjoinRoot.lift_root,map_one,hy]
  · right
    obtain ⟨a,ha,he⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hu)
    have hgt : k < a := by
      by_contra! hl
      apply h
      have hd : orderOf y ∣ p^k := he ▸ pow_dvd_pow p hl
      obtain ⟨j,hj⟩ := hd
      rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
    exact he.trans (by rw [show a = k+1 by omega])

/-- A certified lower bound on the size of a residue field away from the prime above p. -/
def Gap (p k B : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → IsPrimePow q → p^(k+1) ∣ q-1 → B ≤ q

theorem trivial_gap (p k : ℕ) [Fact p.Prime] : Gap p k (p^(k+1)+1) := by
  intro q hq _ hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem gap_nine : Gap 3 1 19 := by
  intro q hq hpow hd
  norm_num at hd
  by_contra! h
  have he : q = 10 := by omega
  rw [he] at hpow
  exact (by decide : ¬IsPrimePow 10) hpow

variable {ι : Type*} [Fintype ι]

/-- A list of offsets is admissible exactly when its image misses a ramified residue class,
as long as it has fewer entries than the next possible residue field size. -/
theorem short_iff {B : ℕ} (hB : Gap p k B) (a : ι → C p k) (hs : Fintype.card ι < B) :
    Admissible 1 a ↔ ∃ β : ZMod p, ∀ i, β + ρ p k (a i) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := h.fits _ (onto p k)
    exact ⟨ρ p k b,by simpa only [one_mul,map_add] using hb⟩
  · rintro ⟨β,hβ⟩
    apply admissible_of_local
    intro M hm
    let : Field (C p k ⧸ M) := Ideal.Quotient.field M
    let φ := Ideal.Quotient.mk M
    have hf : Fits φ 1 a := by
      by_contra hbad
      obtain ⟨inst,hq⟩ := small_quotient_of_failure φ Ideal.Quotient.mk_surjective hbad
      rcases residue_dichotomy φ with ⟨ψ,hψ⟩ | hfull
      · obtain ⟨b,hb⟩ := onto p k β
        apply hbad
        refine ⟨b,fun i hi => hβ i (ψ.injective ?_)⟩
        rw [hψ,RingHom.comp_apply,one_mul,map_add,hb] at hi
        rw [map_zero]
        exact hi
      · have hn := ((primitive p k).isUnit (pos p k).ne').map φ
        have hd := orderOf_dvd_of_pow_eq_one
          (FiniteField.pow_card_sub_one_eq_one (φ (ξ p k)) hn.ne_zero)
        rw [hfull] at hd
        have hu := hB _ Fintype.one_lt_card (FiniteField.isPrimePow_card _) hd
        omega
    obtain ⟨b,hb⟩ := hf
    exact ⟨b,fun i hi => hb i (Ideal.Quotient.eq_zero_iff_mem.mpr hi)⟩

#print axioms residue_dichotomy
#print axioms gap_nine
#print axioms short_iff
end
end YYTbit.PrimePower
