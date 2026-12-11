import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (V : Type) [DecidableEq V] (root : V) (fresh : ℕ → Finset V → V),
    Function.Injective (Function.uncurry fresh) →
    (∀ s σ, fresh s σ ≠ root) →
    let C : ℕ → Finset (Finset V) :=
      Nat.rec ({ {root} } : Finset (Finset V)) (fun s old =>
        old ∪ (old.filter (fun σ => σ.card ≤ m)).biUnion
          (fun σ => σ.powerset.image (fun β => insert (fresh (s + 1) σ) β)))
    let topDegreeFaces (n : ℕ) := (C n).filter (fun σ => σ.card = m)
    let upperDegree (n : ℕ) (σ : Finset V) :=
      ((C n).filter (fun τ => σ ⊆ τ ∧ τ.card = σ.card + 1)).card
    let mass (k n : ℕ) : ℝ :=
      (Nat.cast (((topDegreeFaces n).filter (fun σ => upperDegree n σ = k)).card) : ℝ) /
        (Nat.cast ((topDegreeFaces n).card) : ℝ)
    let growth : Matrix (Fin m) (Fin m) ℝ := fun i j =>
      (if i = j then 1 else 0) + (Nat.cast (Nat.choose (j.val + 1) i.val) : ℝ)
    ∃ g : ℝ, 1 < g ∧
      IsGreatest {x : ℝ | Polynomial.eval x growth.charpoly = 0} g ∧
      ∃ p : ℕ → ℝ,
        (∀ k : ℕ, Filter.Tendsto (fun n : ℕ => mass k n) Filter.atTop (nhds (p k))) ∧
        ∃ A : ℝ, 0 < A ∧
          Filter.Tendsto (fun k : ℕ => p k * g ^ k) Filter.atTop (nhds A)
