-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import ResidueGap

@[expose] public section
open Finset
namespace YYTbit.PrimePower
open YYTbit.ResidueBarrier
noncomputable section
variable {p k B : ℕ} [hp : Fact p.Prime] {J ι : Type*} [Fintype J]

def rows (u v : J → C p k) (a : ι → C p k) (e : J × ι) : C p k :=
  u e.1 * a e.2 + v e.1

def allowed (u v : J → C p k) (β : ZMod p) : Finset (ZMod p) :=
  univ.filter fun t => ∀ j, β + (ρ p k (u j) * t + ρ p k (v j)) ≠ 0

theorem affine_iff [Fintype ι] (hB : Gap p k B) (u v : J → C p k) (a : ι → C p k)
    (hs : Fintype.card J * Fintype.card ι < B) :
    Admissible 1 (rows u v a) ↔ ∃ β, ∀ i, ρ p k (a i) ∈ allowed u v β := by
  rw [short_iff hB _ (by rwa [Fintype.card_prod])]
  simp only [Prod.forall,rows,map_add,map_mul,allowed,mem_filter,mem_univ,true_and]
  exact exists_congr (fun _ => forall_comm)

theorem full_residues (p k : ℕ) [Fact p.Prime] :
    Function.Bijective (fun i => ρ p k (geomPrefix p k p i)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨residues_injective _ (prefix_clique k (le_refl p)), by rw [Fintype.card_fin,ZMod.card]⟩

/-- Lift any subset of the residue line to a sequence with pairwise unit differences. -/
theorem lift_subset (p k : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) :
    ∃ a : Fin s.card → C p k, UnitClique a ∧ ∀ i, ρ p k (a i) ∈ s := by
  let e := Equiv.ofBijective _ (full_residues p k)
  let f : Fin s.card → Fin p := fun i => e.symm ((s.equivFin.symm i).val)
  have hi : Function.Injective f := by
    intro i j hij
    exact s.equivFin.symm.injective (Subtype.ext (e.symm.injective hij))
  refine ⟨geomPrefix p k p ∘ f, fun i j hij => prefix_clique k (le_refl p) _ _ (hi.ne hij), ?_⟩
  intro i
  change e (e.symm (s.equivFin.symm i).val) ∈ s
  rw [e.apply_symm_apply]
  exact (s.equivFin.symm i).property

def maxAllowed (u v : J → C p k) : ℕ :=
  univ.sup (fun β => (allowed u v β).card)

/-- Exact optimization for a common translation across many affine rows. -/
theorem affine_optimal (hB : Gap p k B) (u v : J → C p k)
    (hs : Fintype.card J * p < B) :
    IsGreatest {n : ℕ | ∃ a : Fin n → C p k, UnitClique a ∧ Admissible 1 (rows u v a)}
      (maxAllowed u v) := by
  constructor
  · obtain ⟨β,hβ,hmax⟩ := exists_max_image univ (fun t => (allowed u v t).card) univ_nonempty
    have he : maxAllowed u v = (allowed u v β).card :=
      le_antisymm (Finset.sup_le hmax) (le_sup (f := fun t => (allowed u v t).card) hβ)
    rw [he]
    obtain ⟨a,ha,ha'⟩ := lift_subset p k (allowed u v β)
    have hc : (allowed u v β).card ≤ p := by
      simpa only [ZMod.card] using card_le_univ (allowed u v β)
    have ht : Fintype.card J * Fintype.card (Fin (allowed u v β).card) < B := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hs
    exact ⟨a,ha,(affine_iff hB u v a ht).mpr ⟨β,ha'⟩⟩
  · rintro n ⟨a,ha,hg⟩
    have hc : Fintype.card (Fin n) ≤ p := by simpa only [ZMod.card] using clique_bound (ρ p k) ha
    obtain ⟨β,hβ⟩ := (affine_iff hB u v a (lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hs)).mp hg
    let f : Fin n → allowed u v β := fun i => ⟨ρ p k (a i),hβ i⟩
    have hi : Function.Injective f := fun _ _ h => residues_injective (ρ p k) ha (congrArg Subtype.val h)
    have hd := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin,Fintype.card_coe] at hd
    exact hd.trans (le_sup (f := fun t => (allowed u v t).card) (mem_univ β))

theorem six_rows (u v : Fin 6 → C 3 1) :
    IsGreatest {n : ℕ | ∃ a : Fin n → C 3 1, UnitClique a ∧ Admissible 1 (rows u v a)}
      (maxAllowed u v) :=
  affine_optimal gap_nine u v (by simp)

#print axioms affine_iff
#print axioms affine_optimal
#print axioms six_rows
end
end YYTbit.PrimePower
