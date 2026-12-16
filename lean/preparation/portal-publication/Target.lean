import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def primeSums369 {p : ℕ} {E : Type} (M : Matroid E) (w : E → ZMod p) : Set (ZMod p) :=
  {s | ∃ B : Finset E, M.IsBase (B : Set E) ∧ ∑ b ∈ B, w b = s}

noncomputable def primeRanks369 {p : ℕ} [NeZero p] {E : Type}
    (M : Matroid E) (w : E → ZMod p) : ℕ :=
  ∑ g : ZMod p, (M.eRk (w ⁻¹' {g})).toNat

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (E : Type) [Finite E] (M : Matroid E),
    M.E = Set.univ → ∀ w : E → ZMod p,
      min p (primeRanks369 M w + 1 - M.eRank.toNat) ≤ (primeSums369 M w).ncard