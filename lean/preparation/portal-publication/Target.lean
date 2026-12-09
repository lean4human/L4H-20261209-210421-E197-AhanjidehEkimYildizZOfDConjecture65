import Mathlib

/-- The finite type of all collections of k loop-free, vertex-disjoint unordered edges. -/
noncomputable def aey65Matching (n k : ℕ) :=
  { M : Finset (Sym2 (Fin n)) // M.card = k ∧
    (∀ e ∈ M, ¬ e.IsDiag) ∧
    (M : Set (Sym2 (Fin n))).Pairwise (fun e f => Disjoint e.toFinset f.toFinset) }

/-- Count the matchings of size i whose edges lie in G. -/
noncomputable def aey65MatchingCount {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  Nat.card {M : aey65Matching n i // ∀ e ∈ M.val, e ∈ G.edgeSet}

/-- The maximum number of edges in a matching. -/
noncomputable def aey65MatchingNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {i | 0 < aey65MatchingCount G i}

/-- One vertex has degree d - 1 and all other vertices have degree d. -/
def aey65IsAlmostRegular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ w, G.degree w = d - 1 ∧ ∀ v, v ≠ w → G.degree v = d

/-- Deleting any vertex leaves a graph with a perfect matching. -/
def aey65IsFactorCritical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, ∃ M : (G.induce ({v}ᶜ : Set (Fin n))).Subgraph, M.IsPerfectMatching

open Classical in
/-- The minimum matching number in Definition 4.2 of arXiv:2207.02271v1. -/
noncomputable def aey65Z (d : ℕ) : ℕ :=
  sInf {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (if Even d then G.IsRegularOfDegree d else aey65IsAlmostRegular G d) ∧ G.CliqueFree 3 ∧
      aey65IsFactorCritical G ∧ aey65MatchingNumber G = m}

/-- Ahanjideh–Ekim–Yıldız Conjecture 6.5. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 21 ≤ d → Odd d → aey65Z d = 5 * (d + 1) / 4
