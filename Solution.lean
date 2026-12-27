-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), Sun Yat-sen University. Prepared with GPT-6 in Codex.
module

public import SevenFinal

@[expose] public section
/-!
# A sharp seven-translate threshold for exceptional triples at conductor nine

Pairwise unit differences force a list to inject into every residue field.
The smallest field suffices for a short list of affine images. At conductor
nine the next field has 19 elements, so a count alone stops at six triples.
A particular triple survives seven common-slope rows. Each triple can be
defeated with eight. When slopes may differ we optimize *after* seeing
the rows. The outer translate may depend on the finite sieve.

All proofs use the modules imported via SevenFinal.
-/
open Finset Polynomial
namespace CyclotomicSieve
noncomputable section

/-- Every difference between distinct positions is a unit of the ring. -/
def Exceptional {A ι : Type*} [CommRing A] (a : ι → A) : Prop :=
  ∀ i j, i ≠ j → IsUnit (a j - a i)

/-- A single translate of the dilated list avoids every ideal of the given finite sieve. -/
def Admissible {A ι : Type*} [CommRing A] (z : A) (a : ι → A) : Prop :=
  ∀ S : Finset (Ideal A), (∀ M ∈ S, M.IsMaximal) →
    ∃ b : A, ∀ M ∈ S, ∀ i, b + z * a i ∉ M

/-- The cyclotomic ring with conductor p^(k+1), presented as an integral quotient. -/
abbrev C (p k : ℕ) := AdjoinRoot (cyclotomic (p^(k+1)) ℤ)

/-- The distinguished root of unity in this presentation. -/
def ξ (p k : ℕ) : C p k := AdjoinRoot.root _

/-- Reduction to the ramified residue field by sending the root to one. -/
def ρ (p k : ℕ) [Fact p.Prime] : C p k →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 (by
    rw [eval₂_one_cyclotomic_prime_pow,CharP.cast_eq_zero (ZMod p) p])

/-- A lower bound for every prime power congruent to one modulo the conductor. -/
def Gap (p k B : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → IsPrimePow q → p^(k+1) ∣ q-1 → B ≤ q

variable {p k B : ℕ} [Fact p.Prime] {ι J : Type*}

/-- The affine row j applied to the position i, retaining multiplicities. -/
def rows (u v : J → C p k) (a : ι → C p k) (e : J × ι) : C p k :=
  u e.1 * a e.2 + v e.1

/-- Maximum number of allowed residues for a common translation modulo p. -/
def capacity [Fintype J] (u v : J → C p k) : ℕ :=
  univ.sup (fun β : ZMod p => (univ.filter (fun t : ZMod p =>
    ∀ j, β + (ρ p k (u j) * t + ρ p k (v j)) ≠ 0)).card)

/-- The ring of conductor nine. -/
abbrev R := C 3 1

/-- The list (0, 1, ξ + ξ⁻¹), using ξ⁸ for the inverse of ξ. -/
def special : Fin 3 → R := ![0, 1, ξ 3 1 + ξ 3 1 ^ 8]

/-- Passing the single ramified test. The shift is common to the entire list. -/
def Passes (a : ι → R) : Prop := ∃ β : ZMod 3, ∀ i, β + ρ 3 1 (a i) ≠ 0

/-- Geometric sums with a common slope and shifts 39 n j, as in Theorem 5. -/
def exampleRows (n r : ℕ) : Fin r × Fin n → R :=
  rows (fun _ : Fin r => if n = 3 then 39 else 1)
    (fun j => 39 * (n : R) * (j.val : R)) (fun i => ∑ l ∈ range i.val, ξ 3 1 ^ l)

/-- Theorem 6, first part. The same triple works for every common slope and seven shifts. -/
theorem common_seven :
    Exceptional special ∧ ∀ (z : R) (v : Fin 7 → R),
      (Admissible 1 (rows (fun _ => z) v special) ↔ Passes (rows (fun _ => z) v special)) :=
  ⟨YYTbit.PrimePower.Nine.exceptional_units, YYTbit.PrimePower.Nine.common_seven⟩

/-- Theorem 6, second part. For every prescribed triple there are eight defeating shifts. -/
theorem obstruction_eight (a : Fin 3 → R) (ha : Exceptional a) :
    ∃ v : Fin 8 → R, (∀ j, ρ 3 1 (v j) = 0) ∧
      Passes (rows (fun _ => 39) v a) ∧ ¬ Admissible 1 (rows (fun _ => 39) v a) :=
  YYTbit.PrimePower.Nine.eight_obstructs a ha

/-- Theorem 9. For arbitrary slopes the positions may be chosen after seeing the seven rows. -/
theorem optimal_seven (u v : Fin 7 → R) :
    IsGreatest {n : ℕ | ∃ a : Fin n → R, Exceptional a ∧ Admissible 1 (rows u v a)}
      (capacity u v) :=
  YYTbit.PrimePower.Nine.optimal_seven u v

/-- Theorem 5. The indicated lists first fail at respectively 19, 10 and 7 rows. -/
theorem first_examples {n r : ℕ}
    (h : (n = 1 ∧ r = 19) ∨ (n = 2 ∧ r = 10) ∨ (n = 3 ∧ r = 7)) :
    Exceptional (fun i : Fin n => ∑ l ∈ range i.val, ξ 3 1 ^ l) ∧
    Passes (exampleRows n r) ∧ ¬ Admissible 1 (exampleRows n r) ∧
    (∀ m < r, Admissible 1 (exampleRows n m)) :=
  YYTbit.PrimePower.Nine.exact_examples h

/-- The conductor-nine criterion for lists of at most 36 offsets, including repetitions. -/
theorem two_places [Fintype ι] (a : ι → R) (hs : Fintype.card ι ≤ 36) :
    Admissible 1 a ↔ Passes a ∧ (∀ φ : R →+* ZMod 19, ∃ w, ∀ i, φ (a i) ≠ w) :=
  YYTbit.PrimePower.Nine.two_place_criterion a hs

/-- Theorem 4 for a prime power conductor. The maximum includes the empty sequence. -/
theorem affine_optimal [Fintype J] (hB : Gap p k B) (u v : J → C p k)
    (hs : Fintype.card J * p < B) :
    IsGreatest {n : ℕ | ∃ a : Fin n → C p k, Exceptional a ∧ Admissible 1 (rows u v a)}
      (capacity u v) :=
  YYTbit.PrimePower.affine_optimal hB u v hs

/-- Lemma 3. The ramified test suffices for any shorter list, without unit hypotheses. -/
theorem short_list [Fintype ι] (hB : Gap p k B) (a : ι → C p k) (hs : Fintype.card ι < B) :
    Admissible 1 a ↔ ∃ β : ZMod p, ∀ i, β + ρ p k (a i) ≠ 0 :=
  YYTbit.PrimePower.short_iff hB a hs

/-- Theorem 2. Exact maximal length for one dilation. -/
theorem one_row (z : C p k) :
    IsGreatest {n : ℕ | ∃ a : Fin n → C p k, Exceptional a ∧ Admissible z a}
      (if ρ p k z = 0 then p else p-1) :=
  YYTbit.PrimePower.optimal z

/-- Lemma 1. In a commutative ring, only fields of the same size as the list can obstruct it. -/
theorem unit_criterion {A : Type*} [CommRing A] [Fintype ι] {z : A} {a : ι → A}
    (ha : Exceptional a) :
    Admissible z a ↔ ∀ M : Ideal A, M.IsMaximal →
      ∀ [Fintype (A ⧸ M)], Fintype.card (A ⧸ M) = Fintype.card ι → z ∈ M :=
  YYTbit.ResidueBarrier.admissible_iff_minimal ha

end
end CyclotomicSieve

#print axioms CyclotomicSieve.common_seven
#print axioms CyclotomicSieve.obstruction_eight
#print axioms CyclotomicSieve.optimal_seven
#print axioms CyclotomicSieve.first_examples
#print axioms CyclotomicSieve.two_places
#print axioms CyclotomicSieve.affine_optimal
#print axioms CyclotomicSieve.short_list
#print axioms CyclotomicSieve.one_row
#print axioms CyclotomicSieve.unit_criterion
