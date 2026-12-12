import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V →
    (G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    G.CliqueFree 5 →
    (∀ u v : V, G.Adj u v →
      (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card ≤ 2) →
    ∀ z : ℂ,
      Polynomial.aeval z
        (∑ j ∈ Finset.range (Fintype.card V + 1),
          Polynomial.C ((G.cliqueFinset j).card : ℤ) * Polynomial.X ^ j) = 0 →
      z.im = 0
