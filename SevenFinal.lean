-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import SevenLocal
public import NineCriterion
public import EightCover

@[expose] public section
open Finset
namespace YYTbit.PrimePower.Nine
open YYTbit.ResidueBarrier
noncomputable section

/-- A single fixed triple works for seven arbitrary translates with a common slope. -/
theorem common_seven (z : R) (v : Fin 7 → R) :
    Admissible 1 (rows (fun _ => z) v exceptional) ↔
      ∃ β : ZMod 3, ∀ e, β + ρ 3 1 (rows (fun _ => z) v exceptional e) ≠ 0 := by
  rw [two_place_criterion _ (by simp)]
  apply and_iff_left_of_imp
  intro _ φ
  obtain ⟨c,w,hw⟩ := local_seven (fun _ => φ z) (fun j => φ (v j)) (image_cubic φ)
  refine ⟨w-φ z*c,?_⟩
  rintro ⟨j,i⟩ he
  apply hw j i
  simp only [rows,map_add,map_mul,image_exceptional] at he
  linear_combination he

/-- The common-slope guarantee is sharp for a triple chosen in advance. -/
theorem sharp_seven :
    (∃ a : Fin 3 → R, UnitClique a ∧ ∀ (z : R) (v : Fin 7 → R),
      ((∃ β : ZMod 3, ∀ e, β + ρ 3 1 (rows (fun _ => z) v a e) ≠ 0) →
        Admissible 1 (rows (fun _ => z) v a))) ∧
    (∀ a : Fin 3 → R, UnitClique a → ∃ v : Fin 8 → R,
      (∃ β : ZMod 3, ∀ e, β + ρ 3 1 (rows (fun _ => 39) v a e) ≠ 0) ∧
      ¬Admissible 1 (rows (fun _ => 39) v a)) := by
  refine ⟨⟨exceptional,exceptional_units,fun z v => (common_seven z v).mpr⟩,?_⟩
  intro a ha
  obtain ⟨v,_,h⟩ := eight_obstructs a ha
  exact ⟨v,h⟩

theorem mem_allowed {J : Type*} [Fintype J] {u v : J → R} {β t : ZMod 3} :
    t ∈ allowed u v β ↔ ∀ j, β + (ρ 3 1 (u j) * t + ρ 3 1 (v j)) ≠ 0 := by
  simp only [allowed,mem_filter,mem_univ,true_and]

theorem move_seven (u v : Fin 7 → R) {β : ZMod 3} (hb : ∀ t, t ∈ allowed u v β) :
    ∃ c : R, Admissible 1 (rows u v (fun i => exceptional i + c)) := by
  classical
  choose s w hw using fun φ : Place =>
    local_seven (fun j => φ (u j)) (fun j => φ (v j)) (image_cubic φ)
  obtain ⟨c,hc⟩ := interpolate s
  refine ⟨c,(two_place_criterion _ (by simp)).mpr ⟨⟨β,?_⟩,?_⟩⟩
  · rintro ⟨j,i⟩
    have ht := (mem_allowed.mp (hb (ρ 3 1 (exceptional i + c)))) j
    simpa only [rows,map_add,map_mul] using ht
  · intro φ
    refine ⟨w φ,?_⟩
    rintro ⟨j,i⟩
    simp only [rows,map_add,map_mul,image_exceptional,hc]
    exact hw φ j i

/-- The optimal length for seven affine rows is still computed entirely over F₃.
At length three the witnessing sequence is allowed to depend on the rows. -/
theorem optimal_seven (u v : Fin 7 → R) :
    IsGreatest {n : ℕ | ∃ a : Fin n → R, UnitClique a ∧ Admissible 1 (rows u v a)}
      (maxAllowed u v) := by
  constructor
  · obtain ⟨β,hβ,hmax⟩ := exists_max_image univ (fun t => (allowed u v t).card) univ_nonempty
    have he : maxAllowed u v = (allowed u v β).card :=
      le_antisymm (Finset.sup_le hmax) (le_sup (f := fun t => (allowed u v t).card) hβ)
    have hc : (allowed u v β).card ≤ 3 := by
      simpa only [ZMod.card] using card_le_univ (allowed u v β)
    rw [he]
    by_cases h3 : (allowed u v β).card = 3
    · have hfull : allowed u v β = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,ZMod.card,h3])
      obtain ⟨c,hc'⟩ := move_seven u v (β := β) (by simp [hfull])
      rw [h3]
      refine ⟨fun i => exceptional i + c,?_,hc'⟩
      intro i j hij
      rw [add_sub_add_right_eq_sub]
      exact exceptional_units i j hij
    · obtain ⟨a,ha,ha'⟩ := lift_subset 3 1 (allowed u v β)
      have ht : Fintype.card (Fin 7) * Fintype.card (Fin (allowed u v β).card) < 19 := by
        rw [Fintype.card_fin,Fintype.card_fin]
        omega
      exact ⟨a,ha,(affine_iff gap_nine u v a ht).mpr ⟨β,ha'⟩⟩
  · rintro n ⟨a,ha,hg⟩
    obtain ⟨b,hb⟩ := hg.fits _ (onto 3 1)
    let β := ρ 3 1 b
    have hβ : ∀ i, ρ 3 1 (a i) ∈ allowed u v β := by
      intro i
      refine mem_allowed.mpr (fun j => ?_)
      simpa only [one_mul,rows,map_add,map_mul,β] using hb (j,i)
    let f : Fin n → allowed u v β := fun i => ⟨ρ 3 1 (a i),hβ i⟩
    have hi : Function.Injective f := fun _ _ h => residues_injective (ρ 3 1) ha (congrArg Subtype.val h)
    have hd := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin,Fintype.card_coe] at hd
    exact hd.trans (le_sup (f := fun t => (allowed u v t).card) (mem_univ β))

#print axioms common_seven
#print axioms sharp_seven
#print axioms optimal_seven
end
end YYTbit.PrimePower.Nine
