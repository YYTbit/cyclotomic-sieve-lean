module

public import Mathlib

@[expose] public section

-- 杨颖涛 · 中山大学计算机学院 · YYTbit
-- Yingtao Yang · School of Computer Science and Engineering, Sun Yat-sen University
-- Local obstruction for admissible cliques of unit differences, prepared with GPT-6 / Codex.
namespace YYTbit.ResidueBarrier

variable {R F ι : Type*} [CommRing R] [Field F] [Fintype F] [Fintype ι]

def UnitClique (a : ι → R) : Prop :=
  ∀ i j, i ≠ j → IsUnit (a j - a i)

def Fits (φ : R →+* F) (z : R) (a : ι → R) : Prop :=
  ∃ b : R, ∀ i, φ (b + z * a i) ≠ 0

omit [Fintype F] [Fintype ι] in
theorem residues_injective (φ : R →+* F) {a : ι → R} (h : UnitClique a) :
    Function.Injective fun i => φ (a i) := by
  intro i j e
  change φ (a i) = φ (a j) at e
  by_contra hij
  have hn := ((h i j hij).map φ).ne_zero
  exact hn (by rw [map_sub, e, sub_self])

theorem clique_bound (φ : R →+* F) {a : ι → R} (h : UnitClique a) :
    Fintype.card ι ≤ Fintype.card F :=
  Fintype.card_le_of_injective _ (residues_injective φ h)

theorem fits_iff (φ : R →+* F) (hs : Function.Surjective φ) {z : R} {a : ι → R}
    (h : UnitClique a) :
    Fits φ z a ↔ φ z = 0 ∨ Fintype.card ι < Fintype.card F := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    by_cases hn : φ z = 0
    · exact Or.inl hn
    right
    let f := fun i => φ (b + z * a i)
    have hi : Function.Injective f := by
      intro i j e
      simp only [f, map_add, map_mul, add_right_inj] at e
      exact residues_injective φ h (mul_left_cancel₀ hn e)
    exact Fintype.card_lt_of_injective_of_notMem f hi (b := 0)
      (by rintro ⟨i,hi⟩; exact hb i hi)
  · rintro (hz | hlt)
    · exact ⟨1, fun i => by simp [hz]⟩
    by_contra hbad
    unfold Fits at hbad
    push Not at hbad
    have hf : Function.Surjective (fun i => -(φ z * φ (a i))) := by
      intro w
      obtain ⟨b,rfl⟩ := hs w
      obtain ⟨i,hi⟩ := hbad b
      rw [map_add, map_mul] at hi
      exact ⟨i,(eq_neg_of_add_eq_zero_left hi).symm⟩
    exact (not_le_of_gt hlt) (Fintype.card_le_of_surjective _ hf)

/-- A three-point unit clique from a root of the real cubic polynomial. -/
def triangle (t : R) : Fin 3 → R := ![0,1,-t]

theorem triangle_units {t : R} (ht : t^3 - 3*t - 1 = 0) : UnitClique (triangle t) := by
  have hu : IsUnit t := by
    refine isUnit_iff_dvd_one.mpr ⟨t^2 - 3, ?_⟩
    symm
    linear_combination ht
  have hv : IsUnit (t+1) := by
    refine isUnit_iff_dvd_one.mpr ⟨-(t^2-t-2), ?_⟩
    symm
    linear_combination -ht
  have hq : IsUnit (-t - 1) := by simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hv.neg
  have hneg : IsUnit (-1 : R) := isUnit_one.neg
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [triangle, sub_neg_eq_add, add_comm]

noncomputable section
open Polynomial
abbrev I₉ : Ideal (Polynomial ℤ) := Ideal.span {(X^6 + X^3 + 1 : ℤ[X])}
abbrev R₉ := Polynomial ℤ ⧸ I₉

def residue : R₉ →+* ZMod 3 :=
  Ideal.Quotient.lift I₉ (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 3)) 1) (by
    intro p hp
    rw [I₉, Ideal.mem_span_singleton] at hp
    obtain ⟨q,rfl⟩ := hp
    rw [map_mul, map_add, map_add, map_pow, map_pow, map_one]
    simp only [coe_eval₂RingHom, eval₂_X, one_pow]
    rw [show (1:ZMod 3)+1+1=0 by decide,zero_mul])

theorem residue_surjective : Function.Surjective residue := by
  intro w
  exact ⟨w.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem three_bound {a : ι → R₉} (h : UnitClique a) : Fintype.card ι ≤ 3 := by
  simpa only [ZMod.card] using clique_bound residue h

theorem admissible_iff {a : ι → R₉} (h : UnitClique a) (z : R₉) :
    Fits residue z a ↔ residue z = 0 ∨ Fintype.card ι ≤ 2 := by
  rw [fits_iff residue residue_surjective h,ZMod.card]
  exact or_congr Iff.rfl (by omega)

def t₉ : R₉ :=
  let x : R₉ := Ideal.Quotient.mk I₉ X; -(x + x^8)

set_option maxHeartbeats 800000 in
theorem cubic_nine : t₉^3 - 3*t₉ - 1 = 0 := by
  let x : R₉ := Ideal.Quotient.mk I₉ X
  have he : x^6+x^3+1=0 := by
    have h : Ideal.Quotient.mk I₉ (X^6 + X^3 + (1:ℤ[X])) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_add,map_add,map_pow,map_pow,map_one] at h
    exact h
  change (-(x+x^8))^3 - 3 * (-(x+x^8)) - 1 = 0
  linear_combination
    (-x^18+x^15-3*x^11-x^9+3*x^8+x^6-3*x^4+3*x-1) * he

def width (z : R₉) : ℕ := if residue z = 0 then 3 else 2

theorem optimal_size (z : R₉) :
    IsGreatest {n : ℕ | ∃ a : Fin n → R₉, UnitClique a ∧ Fits residue z a} (width z) := by
  classical
  constructor
  · unfold width
    split
    · next hz =>
      exact ⟨triangle t₉, triangle_units cubic_nine,
        (admissible_iff (triangle_units cubic_nine) z).mpr (Or.inl hz)⟩
    · let a : Fin 2 → R₉ := ![0,1]
      have ha : UnitClique a := by
        have hneg : IsUnit (-1 : R₉) := (show IsUnit (1 : R₉) from isUnit_one).neg
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [a]
      exact ⟨a, ha, (admissible_iff ha z).mpr (Or.inr (by simp))⟩
  · rintro n ⟨a,ha,hf⟩
    have hc := three_bound ha
    have hd := (admissible_iff ha z).mp hf
    simp only [Fintype.card_fin] at hc hd
    unfold width
    split <;> aesop

#print axioms fits_iff
#print axioms optimal_size
end
end YYTbit.ResidueBarrier
