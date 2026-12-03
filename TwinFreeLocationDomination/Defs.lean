import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Twin-Free Location-Domination: Core Definitions

This file defines:
- `IsTwinFree G`: no two distinct vertices share the same open or closed neighborhood
- `HasNoIsolated G`: every vertex has at least one neighbor
- `Separates G S A` and `IsMinimalSeparating G S A`
- `IsLocating G S`, `IsDominating G S`, `IsLocatingDominating G S`
- `locatingNumber G` ($L(G)$) and `locatingDominationNumber G` ($\gamma_L(G)$)
-/

namespace TwinFreeLocationDomination

variable {V : Type*}

/-- A simple graph `G` is **twin-free** if every pair of distinct vertices `u ≠ v` is separated by
some third vertex `z ∉ {u, v}`. This is equivalent to having neither false twins (`N(u) = N(v)`)
nor true twins (`N[u] = N[v]`). -/
def IsTwinFree (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ z : V, z ≠ u ∧ z ≠ v ∧ (G.Adj u z ↔ ¬ G.Adj v z)

/-- Equivalence between `IsTwinFree G` and the standard open/closed neighborhood formulation
(no false twins `N(u) = N(v)` and no true twins `N[u] = N[v]`). -/
theorem isTwinFree_iff_ne_neighborSet (G : SimpleGraph V) :
    IsTwinFree G ↔
      ∀ u v : V, u ≠ v →
        G.neighborSet u ≠ G.neighborSet v ∧
        insert u (G.neighborSet u) ≠ insert v (G.neighborSet v) := by
  constructor
  · intro htf u v huv
    obtain ⟨z, hzu, hzv, hsep⟩ := htf u v huv
    constructor
    · intro hEq
      have hz : z ∈ G.neighborSet u ↔ z ∈ G.neighborSet v := by rw [hEq]
      simp only [SimpleGraph.mem_neighborSet] at hz
      tauto
    · intro hEq
      have hz : z ∈ insert u (G.neighborSet u) ↔ z ∈ insert v (G.neighborSet v) := by rw [hEq]
      simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, hzu, hzv, false_or] at hz
      tauto
  · intro h u v huv
    obtain ⟨hfalse, htrue⟩ := h u v huv
    by_cases hadj : G.Adj u v
    · -- True twins ruled out by `htrue`
      by_contra hnone
      push Not at hnone
      apply htrue
      ext z
      simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
      by_cases hzu : z = u
      · subst hzu; simp [hadj.symm]
      · by_cases hzv : z = v
        · subst hzv; simp [hadj]
        · have hiff := hnone z hzu hzv
          simp only [hzu, hzv, false_or]
          tauto
    · -- False twins ruled out by `hfalse`
      by_contra hnone
      push Not at hnone
      apply hfalse
      ext z
      simp only [SimpleGraph.mem_neighborSet]
      by_cases hzu : z = u
      · subst hzu
        exact ⟨fun h1 => (G.loopless.irrefl z h1).elim, fun h2 => (hadj h2.symm).elim⟩
      · by_cases hzv : z = v
        · subst hzv
          exact ⟨fun h1 => (hadj h1).elim, fun h2 => (G.loopless.irrefl z h2).elim⟩
        · have hiff := hnone z hzu hzv
          tauto

/-- A graph `G` has **no isolated vertices** if every vertex has at least one neighbor. -/
def HasNoIsolated (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u

/-- A vertex set `S` **separates** `A` if every pair of distinct vertices in `A` differs in
adjacency to some vertex in `S`. -/
def Separates (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∃ z ∈ S, G.Adj u z ↔ ¬ G.Adj v z

/-- `S` is an inclusion-minimal separating set of `A`. -/
def IsMinimalSeparating (G : SimpleGraph V) (S A : Finset V) : Prop :=
  Separates G S A ∧ ∀ T : Finset V, T ⊂ S → ¬ Separates G T A

/-- `S` is a **locating set** of `G` if every two distinct vertices outside `S` have distinct
neighborhoods in `S`. -/
def IsLocating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∉ S, ∀ v ∉ S, u ≠ v → ∃ z ∈ S, G.Adj u z ↔ ¬ G.Adj v z

/-- `S` is a **dominating set** of `G` if every vertex outside `S` has a neighbor in `S`. -/
def IsDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∉ S, ∃ z ∈ S, G.Adj u z

/-- `S` is a **locating-dominating set** of `G` if it is both locating and dominating. -/
def IsLocatingDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsLocating G S ∧ IsDominating G S

/-- The **locating number** $L(G)$: minimum cardinality of a locating set of `G`. -/
noncomputable def locatingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsLocating G S ∧ S.card = k}

/-- The **locating-domination number** $\gamma_L(G)$: minimum cardinality of a
locating-dominating set of `G`. -/
noncomputable def locatingDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsLocatingDominating G S ∧ S.card = k}

lemma isLocating_univ [Fintype V] (G : SimpleGraph V) : IsLocating G Finset.univ := by
  intro u hu
  exact (hu (Finset.mem_univ u)).elim

lemma isLocatingDominating_univ [Fintype V] (G : SimpleGraph V) :
    IsLocatingDominating G Finset.univ :=
  ⟨isLocating_univ G, fun u hu => (hu (Finset.mem_univ u)).elim⟩

lemma locatingNumber_le_card [Fintype V] (G : SimpleGraph V) {S : Finset V}
    (hS : IsLocating G S) : locatingNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma locatingDominationNumber_le_card [Fintype V] (G : SimpleGraph V) {S : Finset V}
    (hS : IsLocatingDominating G S) : locatingDominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_min_locating [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsLocating G S ∧ S.card = locatingNumber G ∧
      ∀ S' : Finset V, IsLocating G S' → S.card ≤ S'.card := by
  have hne : {k : ℕ | ∃ S : Finset V, IsLocating G S ∧ S.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, isLocating_univ G, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard, fun S' hS' => hcard ▸ locatingNumber_le_card G hS'⟩

lemma exists_min_locatingDominating [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsLocatingDominating G S ∧ S.card = locatingDominationNumber G ∧
      ∀ S' : Finset V, IsLocatingDominating G S' → S.card ≤ S'.card := by
  have hne : {k : ℕ | ∃ S : Finset V, IsLocatingDominating G S ∧ S.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, isLocatingDominating_univ G, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard, fun S' hS' => hcard ▸ locatingDominationNumber_le_card G hS'⟩

lemma Separates.mono {G : SimpleGraph V} {S₁ S₂ A : Finset V}
    (h : Separates G S₁ A) (hsub : S₁ ⊆ S₂) : Separates G S₂ A := by
  intro u hu v hv huv
  obtain ⟨z, hz, hsep⟩ := h u hu v hv huv
  exact ⟨z, hsub hz, hsep⟩

lemma Separates.subset_right {G : SimpleGraph V} {S A₁ A₂ : Finset V}
    (h : Separates G S A₂) (hsub : A₁ ⊆ A₂) : Separates G S A₁ :=
  fun u hu v hv huv => h u (hsub hu) v (hsub hv) huv

/-- Every finite separating set contains an inclusion-minimal separating subset. -/
lemma exists_minimal_separating (G : SimpleGraph V) {S A : Finset V}
    (hsep : Separates G S A) :
    ∃ T ⊆ S, IsMinimalSeparating G T A := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ T : Finset V, T ⊂ S → ¬ Separates G T A
    · exact ⟨S, Finset.Subset.rfl, hsep, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTssub, hTsep⟩ := hmin
      have hTcard : T.card < n := hn ▸ Finset.card_lt_card hTssub
      obtain ⟨M, hMT, hMmin⟩ := ih T.card hTcard hTsep rfl
      exact ⟨M, hMT.trans hTssub.subset, hMmin⟩

/-- Every element of a minimal separating set has a private pair in `A` separated only by it. -/
lemma IsMinimalSeparating.exists_private_pair {G : SimpleGraph V} {S A : Finset V}
    [DecidableEq V] (hmin : IsMinimalSeparating G S A) {x : V} (hx : x ∈ S) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧
      (∀ z ∈ S.erase x, G.Adj u z ↔ G.Adj v z) ∧
      (G.Adj u x ↔ ¬ G.Adj v x) := by
  have hnot : ¬ Separates G (S.erase x) A := hmin.2 (S.erase x) (Finset.erase_ssubset hx)
  unfold Separates at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, huv, hall⟩ := hnot
  have hagree : ∀ z ∈ S.erase x, G.Adj u z ↔ G.Adj v z := by
    intro z hz
    have h1 := hall z hz
    tauto
  obtain ⟨z, hzS, hsep⟩ := hmin.1 u hu v hv huv
  have hzx : z = x := by
    by_contra hne
    have hz' : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hzS⟩
    have := hagree z hz'
    tauto
  subst hzx
  exact ⟨u, hu, v, hv, huv, hagree, hsep⟩

/-- Distinct elements of a minimal separating set have distinct neighborhoods in `A`. -/
lemma IsMinimalSeparating.ne_on_target {G : SimpleGraph V} {S A : Finset V}
    (hmin : IsMinimalSeparating G S A) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ a ∈ A, G.Adj x a ↔ ¬ G.Adj y a := by
  classical
  obtain ⟨u, hu, v, hv, _, hagree, hsep⟩ := hmin.exists_private_pair hx
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hy_eq : G.Adj u y ↔ G.Adj v y := hagree y hy'
  by_cases hux : G.Adj u x
  · have hvx : ¬ G.Adj v x := by tauto
    by_cases huy : G.Adj u y
    · have hvy : G.Adj v y := hy_eq.mp huy
      exact ⟨v, hv, by rw [G.adj_comm x v, G.adj_comm y v]; tauto⟩
    · exact ⟨u, hu, by rw [G.adj_comm x u, G.adj_comm y u]; tauto⟩
  · have hvx : G.Adj v x := by tauto
    by_cases huy : G.Adj u y
    · exact ⟨u, hu, by rw [G.adj_comm x u, G.adj_comm y u]; tauto⟩
    · have hvy : ¬ G.Adj v y := by tauto
      exact ⟨v, hv, by rw [G.adj_comm x v, G.adj_comm y v]; tauto⟩

end TwinFreeLocationDomination
