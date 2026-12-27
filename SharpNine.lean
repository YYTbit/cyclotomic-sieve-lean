-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import AffineSieve

@[expose] public section
open Polynomial Finset
namespace YYTbit.PrimePower.Nine
open YYTbit.ResidueBarrier
noncomputable section
abbrev R := C 3 1
local instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The place at which the exceptional triple becomes an arithmetic progression. -/
def π₁₉ : R →+* ZMod 19 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 19)) (-2) (by
    rw [← eval_map,map_cyclotomic,cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
    simp [sum_range_succ]
    norm_num
    decide)

theorem pi_root : π₁₉ (ξ 3 1) = -2 := AdjoinRoot.lift_root _

theorem pi_onto : Function.Surjective π₁₉ := by
  intro x
  exact ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

/-- All shifts have zero residue at the prime above three. -/
def shifts (n r : ℕ) (j : Fin r) : R := 39 * (n : R) * (j.val : R)

def blocks (n r : ℕ) (z : R) :=
  rows (fun _ : Fin r => z) (shifts n r) (geomPrefix 3 1 n)

theorem test_short {n r : ℕ} (z : R) (h : r*n ≤ 18) :
    Admissible 1 (blocks n r z) ↔
      ∃ β, ∀ j : Fin r, ∀ i : Fin n, β +
        (ρ 3 1 z * ρ 3 1 (geomPrefix 3 1 n i) + ρ 3 1 (shifts n r j)) ≠ 0 := by
  rw [short_iff gap_nine _ (by simpa using Nat.lt_succ_of_le h)]
  simp only [Prod.forall,blocks,rows,map_add,map_mul]

theorem short_translation {ι J : Type*} [Fintype ι] [Fintype J]
    (a : ι → R) (z : R) (d : J → R) (h : Fintype.card J * Fintype.card ι ≤ 18) :
    Admissible 1 (rows (fun _ => z) d a) ↔
      ∃ β, ∀ j, ∀ i, β + (ρ 3 1 z * ρ 3 1 (a i) + ρ 3 1 (d j)) ≠ 0 := by
  rw [short_iff gap_nine _ (by rw [Fintype.card_prod]; exact Nat.lt_succ_of_le h)]
  simp only [Prod.forall,rows,map_add,map_mul]

theorem shift_mod_three (n r : ℕ) (j : Fin r) : ρ 3 1 (shifts n r j) = 0 := by
  simp only [shifts,map_mul,map_ofNat,show (39 : ZMod 3) = 0 by decide,zero_mul]

theorem shift_mod_nineteen (n r : ℕ) (j : Fin r) :
    π₁₉ (shifts n r j) = n * (j.val : ZMod 19) := by
  simp only [shifts,map_mul,map_ofNat,map_natCast,show (39 : ZMod 19) = 1 by decide,one_mul]

theorem prefix_three (n : ℕ) (i : Fin n) : ρ 3 1 (geomPrefix 3 1 n i) = i.val := by
  have h : ρ 3 1 (ξ 3 1) = 1 := AdjoinRoot.lift_root _
  simp [geomPrefix,map_sum,h]

theorem prefix_nineteen (n : ℕ) (i : Fin n) (hn : n ≤ 3) :
    π₁₉ (geomPrefix 3 1 n i) = if i.val = 0 then 0 else if i.val = 1 then 1 else -1 := by
  have hi : i.val < 3 := lt_of_lt_of_le i.isLt hn
  simp only [geomPrefix,map_sum,map_pow,pi_root]
  interval_cases e : i.val <;> norm_num [sum_range_succ]

def step (n : ℕ) : R := if n = 3 then 39 else 1

/-- The ramified field test passes for every number of rows. -/
theorem passes {n : ℕ} (hn : n ≤ 3) (r : ℕ) :
    ∃ β : ZMod 3, ∀ e, β + ρ 3 1 (blocks n r (step n) e) ≠ 0 := by
  refine ⟨1,?_⟩
  rintro ⟨j,i⟩
  simp only [blocks,rows,map_add,map_mul,shift_mod_three,prefix_three,add_zero,step]
  split
  · simp only [map_ofNat,show (39 : ZMod 3) = 0 by decide,zero_mul,add_zero]
    decide
  · have hi : i.val ≤ 1 := by omega
    rw [map_one, one_mul]
    interval_cases e : i.val <;> decide

/-- A transparent field computation for the three distinct covering patterns. -/
theorem cover {n r : ℕ} (hcase : (n = 1 ∧ r = 19) ∨ (n = 2 ∧ r = 10) ∨ (n = 3 ∧ r = 7)) :
    ∀ w : ZMod 19, ∃ j : Fin r, ∃ i : Fin n,
      (if i.val = 0 then 0 else if i.val = 1 then 1 else -1) + n * (j.val : ZMod 19) = w := by
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem obstruction {n r : ℕ} (hcase : (n = 1 ∧ r = 19) ∨ (n = 2 ∧ r = 10) ∨ (n = 3 ∧ r = 7)) :
    ¬ Admissible 1 (blocks n r (step n)) := by
  intro h
  obtain ⟨b,hb⟩ := h.fits π₁₉ pi_onto
  obtain ⟨j,i,he⟩ := cover hcase (-π₁₉ b)
  have hz : π₁₉ (step n) = 1 := by
    unfold step
    split
    · rw [map_ofNat]; decide
    · rw [map_one]
  apply hb (j,i)
  simp only [one_mul,map_add,blocks,rows,map_mul,hz,one_mul,shift_mod_nineteen,
    prefix_nineteen _ _ (show n ≤ 3 by omega), he, add_neg_cancel]

/-- Sharp cutoff for each possible nonempty width. The counterexamples even have a common
slope, with all row offsets vanishing at the place above three. -/
theorem exact_examples {n r : ℕ} (hcase : (n = 1 ∧ r = 19) ∨ (n = 2 ∧ r = 10) ∨ (n = 3 ∧ r = 7)) :
    UnitClique (geomPrefix 3 1 n) ∧
    (∃ β : ZMod 3, ∀ e, β + ρ 3 1 (blocks n r (step n) e) ≠ 0) ∧
    ¬ Admissible 1 (blocks n r (step n)) ∧
    (∀ m < r, Admissible 1 (blocks n m (step n))) := by
  have hn : n ≤ 3 := by omega
  refine ⟨prefix_clique 1 hn, passes hn r, obstruction hcase, fun m hm => ?_⟩
  have h : m*n ≤ 18 := by rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  exact (short_iff gap_nine _ (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)).mpr (passes hn m)

#print axioms short_translation
#print axioms exact_examples
end
end YYTbit.PrimePower.Nine
