-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import SevenCover

@[expose] public section
open Finset
namespace YYTbit.PrimePower.Nine
noncomputable section
local instance primeN : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem avoid_six (S : Finset (Fin 7)) (hs : S.card ≤ 6) (f : Fin 7 → Fin 3 → F) :
    ∃ w : F, ∀ j ∈ S, ∀ i, f j i ≠ w := by
  by_contra! h
  have hf : Function.Surjective (fun e : S × Fin 3 => f e.1 e.2) := by
    intro w
    obtain ⟨j,hj,i,he⟩ := h w
    exact ⟨(⟨j,hj⟩,i),he⟩
  have hd := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card] at hd
  omega

/-- Two directions suffice. Pick a line outside the first parallel class, then a point
on that line outside the remaining lines. -/
theorem mixed_slopes (u v : Fin 7 → F) (a : Fin 3 → F) (hn : ¬∀ j, u j = u 0) :
    ∃ c w : F, ∀ j i, u j * (a i + c) + v j ≠ w := by
  let S := univ.filter (fun j => u j = u 0)
  have hS : S.card ≤ 6 := by
    obtain ⟨l,hl⟩ := not_forall.mp hn
    have hsub : S ⊂ univ := by
      apply ssubset_iff_of_subset (subset_univ _)|>.mpr
      exact ⟨l,mem_univ _,by simp [S,hl]⟩
    have hcard := card_lt_card hsub
    rw [card_univ,Fintype.card_fin] at hcard
    omega
  have hC : Sᶜ.card ≤ 6 := by
    have hpos : 0 < S.card := card_pos.mpr ⟨0,by simp [S]⟩
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨w,hw⟩ := avoid_six S hS (fun j i => u j * a i + v j)
  obtain ⟨c,hc⟩ := avoid_six Sᶜ hC (fun j i => (w - u j * a i - v j) / (u j - u 0))
  refine ⟨c,w+u 0*c,fun j i he => ?_⟩
  by_cases hj : j ∈ S
  · have heq := (mem_filter.mp hj).2
    apply hw j hj i
    rw [heq] at he ⊢
    linear_combination he
  · have hne : u j ≠ u 0 := by simpa only [S,mem_filter,mem_univ,true_and] using hj
    apply hc j (mem_compl.mpr hj) i
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination -he

theorem local_seven (u v : Fin 7 → F) {t : F} (ht : t^3-3*t+1 = 0) :
    ∃ c w : F, ∀ j i, u j * (tri t i + c) + v j ≠ w := by
  by_cases hu : ∀ j, u j = u 0
  · by_cases h0 : u 0 = 0
    · have hns : ¬Function.Surjective v := by
        intro hs
        have h := Fintype.card_le_of_surjective _ hs
        rw [Fintype.card_fin,ZMod.card] at h
        omega
      obtain ⟨w,hw⟩ := not_forall.mp hns
      refine ⟨0,w,fun j i he => hw ⟨j,?_⟩⟩
      simpa only [hu j,h0,zero_mul,zero_add] using he
    · obtain ⟨w,hw⟩ := not_forall.mp (no_seven_cover ht (fun j => v j / u 0))
      refine ⟨0,w*u 0,fun j i he => hw ⟨(j,i),?_⟩⟩
      change v j / u 0 + tri t i = w
      rw [hu j,add_zero] at he
      rw [← eq_sub_iff_add_eq,div_eq_iff h0]
      linear_combination he
  · exact mixed_slopes u v _ hu

#print axioms local_seven
end
end YYTbit.PrimePower.Nine
