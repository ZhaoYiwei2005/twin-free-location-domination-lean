import TwinFreeLocationDomination.Combinatorics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fiber Structure of a Minimum Locating Set in a Twin-Free Graph

Given a twin-free graph `G`, a minimum locating set `S₀`, and an inclusion-minimal subset
`S_ess ⊆ S₀` separating `A = S₀ᶜ`, let `R = S₀ \ S_ess`. This file establishes:

1. **Fiber Structure (`exists_unique_partner`, `cluster_agree_on_S0`)**:
   Every `w ∈ R` agrees on `S₀ \ {w}` with a unique `φ(w) ∈ A`. Each fiber cluster
   `C_x = F_x ∪ {x}` (`x ∈ A_ge1 = φ(R)`) is homogeneous to `S₀ \ F_x` and induces either a
   clique or an independent set.
2. **Killer Lemma 1 (`killer_lemma_1`, `cluster_separated_by_A0`)**:
   Every vertex `y ∈ A_ge1 \ {x}` is homogeneous to `C_x`, so all pairs inside `C_x` are
   separated by `A₀ = A \ A_ge1`.
3. **Killer Lemma 2 (`support_disjoint`, `exists_U_prime`)**:
   The separating supports `U_x ⊆ A₀` of distinct fibers are pairwise disjoint, and their
   minimal separating subsets `U'_x ⊆ U_x` satisfy `|U'_x| = |F_x|`, giving a subset
   `U' ⊆ A₀` of cardinality `|U'| = |R|` that separates every fiber cluster `C_x` and contains
   no isolated vertices.
-/

namespace TwinFreeLocationDomination

section FiberStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bundled structural data for a minimum locating set `S₀` and minimal separating core `S_ess`. -/
structure MinLocCore (G : SimpleGraph V) where
  S0 : Finset V
  hS0_loc : IsLocating G S0
  hS0_min : ∀ S' : Finset V, IsLocating G S' → S0.card ≤ S'.card
  S_ess : Finset V
  hS_ess_sub : S_ess ⊆ S0
  hS_ess_min : IsMinimalSeparating G S_ess S0ᶜ

namespace MinLocCore

open Classical

variable {G : SimpleGraph V} (C : MinLocCore G)

/-- The vertices outside `S₀`. -/
def A : Finset V := C.S0ᶜ

/-- The redundant vertices `R = S₀ \ S_ess`. -/
def R : Finset V := C.S0 \ C.S_ess

lemma mem_A_iff (v : V) : v ∈ C.A ↔ v ∉ C.S0 := by
  simp [A]

lemma R_subset_S0 : C.R ⊆ C.S0 := Finset.sdiff_subset

lemma disjoint_S_ess_R : Disjoint C.S_ess C.R := Finset.disjoint_sdiff

lemma S_ess_union_R : C.S_ess ∪ C.R = C.S0 := Finset.union_sdiff_of_subset C.hS_ess_sub

lemma card_S_ess_add_R : C.S_ess.card + C.R.card = C.S0.card := by
  rw [← Finset.card_union_of_disjoint C.disjoint_S_ess_R, C.S_ess_union_R]

lemma card_A_add_S0 : C.A.card + C.S0.card = Fintype.card V := by
  simp [A, add_comm]

lemma S_ess_subset_erase_of_mem_R {w : V} (hw : w ∈ C.R) : C.S_ess ⊆ C.S0.erase w := by
  intro z hz
  have hne : z ≠ w := by
    intro h; subst h
    exact (Finset.mem_sdiff.mp hw).2 hz
  exact Finset.mem_erase.mpr ⟨hne, C.hS_ess_sub hz⟩

/-- Every `w ∈ R` agrees on `S₀ \ {w}` with a unique vertex `x ∈ A`. -/
lemma exists_unique_partner {w : V} (hw : w ∈ C.R) :
    ∃! x : V, x ∈ C.A ∧ ∀ z ∈ C.S0.erase w, G.Adj w z ↔ G.Adj x z := by
  have hwS0 : w ∈ C.S0 := C.R_subset_S0 hw
  have hnotloc : ¬ IsLocating G (C.S0.erase w) := by
    intro hloc
    have hle := C.hS0_min (C.S0.erase w) hloc
    have hlt := Finset.card_erase_lt_of_mem hwS0
    omega
  unfold IsLocating at hnotloc
  push Not at hnotloc
  obtain ⟨u, hu, v, hv, huv, hagree⟩ := hnotloc
  have hiff : ∀ z ∈ C.S0.erase w, G.Adj u z ↔ G.Adj v z := fun z hz => by
    have := hagree z hz; tauto
  have hS_ess_sub' := C.S_ess_subset_erase_of_mem_R hw
  have hmem_or : ∀ y, y ∉ C.S0.erase w → y = w ∨ y ∈ C.A := by
    intro y hy
    by_cases hyw : y = w
    · exact Or.inl hyw
    · right
      rw [C.mem_A_iff]
      intro hyS0
      exact hy (Finset.mem_erase.mpr ⟨hyw, hyS0⟩)
  -- `u` and `v` cannot both lie in `A`, since `S_ess ⊆ S₀.erase w` separates `A`.
  have hnotboth : ¬ (u ∈ C.A ∧ v ∈ C.A) := by
    rintro ⟨huA, hvA⟩
    obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 u huA v hvA huv
    have := hiff z (hS_ess_sub' hz)
    tauto
  have hex : ∃ x ∈ C.A, ∀ z ∈ C.S0.erase w, G.Adj w z ↔ G.Adj x z := by
    rcases hmem_or u hu with rfl | huA
    · rcases hmem_or v hv with rfl | hvA
      · exact (huv rfl).elim
      · exact ⟨v, hvA, hiff⟩
    · rcases hmem_or v hv with rfl | hvA
      · exact ⟨u, huA, fun z hz => (hiff z hz).symm⟩
      · exact (hnotboth ⟨huA, hvA⟩).elim
  obtain ⟨x, hxA, hxag⟩ := hex
  refine ⟨x, ⟨hxA, hxag⟩, ?_⟩
  rintro x' ⟨hx'A, hx'ag⟩
  by_contra hne
  obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 x' hx'A x hxA hne
  have h1 := hxag z (hS_ess_sub' hz)
  have h2 := hx'ag z (hS_ess_sub' hz)
  tauto

/-- The unique collision partner `φ(w) ∈ A` of `w ∈ R` on `S₀ \ {w}`. -/
noncomputable def phi (w : V) : V :=
  if hw : w ∈ C.R then Classical.choose (C.exists_unique_partner hw) else w

lemma phi_mem_A {w : V} (hw : w ∈ C.R) : C.phi w ∈ C.A := by
  simp only [phi, hw, dite_true]
  exact (Classical.choose_spec (C.exists_unique_partner hw)).1.1

lemma phi_agree {w : V} (hw : w ∈ C.R) {z : V} (hz : z ∈ C.S0.erase w) :
    G.Adj w z ↔ G.Adj (C.phi w) z := by
  simp only [phi, hw, dite_true]
  exact (Classical.choose_spec (C.exists_unique_partner hw)).1.2 z hz

lemma phi_agree_S_ess {w : V} (hw : w ∈ C.R) {z : V} (hz : z ∈ C.S_ess) :
    G.Adj w z ↔ G.Adj (C.phi w) z :=
  C.phi_agree hw (C.S_ess_subset_erase_of_mem_R hw hz)

/-- The image `A_ge1 = φ(R) ⊆ A` of fiber base vertices. -/
noncomputable def A_ge1 : Finset V := C.R.image C.phi

/-- The non-base vertices `A₀ = A \ A_ge1`. -/
noncomputable def A0 : Finset V := C.A \ C.A_ge1

/-- The fiber `F_x = φ⁻¹(x) ⊆ R` above `x`. -/
noncomputable def fiber (x : V) : Finset V := C.R.filter (fun w => C.phi w = x)

/-- The fiber cluster `C_x = F_x ∪ {x}`. -/
noncomputable def cluster (x : V) : Finset V := insert x (C.fiber x)

lemma A_ge1_subset_A : C.A_ge1 ⊆ C.A := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  exact C.phi_mem_A hw

lemma A0_subset_A : C.A0 ⊆ C.A := Finset.sdiff_subset

lemma fiber_subset_R (x : V) : C.fiber x ⊆ C.R := Finset.filter_subset _ _

lemma fiber_subset_S0 (x : V) : C.fiber x ⊆ C.S0 := (C.fiber_subset_R x).trans C.R_subset_S0

lemma notMem_fiber_of_mem_A {x : V} (hx : x ∈ C.A) : x ∉ C.fiber x := by
  intro h
  have hxS0 := C.fiber_subset_S0 x h
  exact (C.mem_A_iff x).mp hx hxS0

lemma fiber_nonempty_of_mem_A_ge1 {x : V} (hx : x ∈ C.A_ge1) : (C.fiber x).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩

lemma mem_fiber_iff {x w : V} : w ∈ C.fiber x ↔ w ∈ C.R ∧ C.phi w = x :=
  Finset.mem_filter

/-- Two distinct vertices `w₁, w₂ ∈ F_x` have the same adjacency to `x` and to each other. -/
lemma fiber_clique_or_indep {x w₁ w₂ : V}
    (hw₁ : w₁ ∈ C.fiber x) (hw₂ : w₂ ∈ C.fiber x) (hne : w₁ ≠ w₂) :
    (G.Adj w₁ w₂ ↔ G.Adj x w₂) ∧ (G.Adj w₁ x ↔ G.Adj w₂ x) := by
  obtain ⟨hw₁R, hphi₁⟩ := C.mem_fiber_iff.mp hw₁
  obtain ⟨hw₂R, hphi₂⟩ := C.mem_fiber_iff.mp hw₂
  have h1 : G.Adj w₁ w₂ ↔ G.Adj x w₂ := by
    rw [← hphi₁]
    exact C.phi_agree hw₁R (Finset.mem_erase.mpr ⟨hne.symm, C.R_subset_S0 hw₂R⟩)
  have h2 : G.Adj w₂ w₁ ↔ G.Adj x w₁ := by
    rw [← hphi₂]
    exact C.phi_agree hw₂R (Finset.mem_erase.mpr ⟨hne, C.R_subset_S0 hw₁R⟩)
  refine ⟨h1, ?_⟩
  rw [G.adj_comm w₁ x, G.adj_comm w₂ x, ← h1, G.adj_comm w₁ w₂, h2]

/-- Any two vertices in `C_x = F_x ∪ {x}` agree on every `z ∈ S₀ \ {u, v}`. -/
lemma cluster_agree_on_S0 {x u v z : V}
    (hu : u ∈ C.cluster x) (hv : v ∈ C.cluster x)
    (hzS0 : z ∈ C.S0) (hzu : z ≠ u) (hzv : z ≠ v) :
    G.Adj u z ↔ G.Adj v z := by
  have h_one : ∀ a ∈ C.cluster x, z ≠ a → (G.Adj a z ↔ G.Adj x z) := by
    intro a ha hza
    rcases Finset.mem_insert.mp ha with rfl | haF
    · rfl
    · obtain ⟨haR, hphi⟩ := C.mem_fiber_iff.mp haF
      rw [← hphi]
      exact C.phi_agree haR (Finset.mem_erase.mpr ⟨hza, hzS0⟩)
  exact (h_one u hu hzu).trans (h_one v hv hzv).symm

/-- Any two distinct vertices in `C_x` have the same adjacency to `x` (when neither is `x`). -/
lemma cluster_agree_on_x {x u v : V}
    (hu : u ∈ C.cluster x) (hv : v ∈ C.cluster x)
    (huv : u ≠ v) (hux : x ≠ u) (hvx : x ≠ v) :
    G.Adj u x ↔ G.Adj v x := by
  have huF : u ∈ C.fiber x := by
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact (hux rfl).elim
    · exact h
  have hvF : v ∈ C.fiber x := by
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact (hvx rfl).elim
    · exact h
  exact (C.fiber_clique_or_indep huF hvF huv).2

/-- **Killer Lemma 1 (No-Internal-Separator Lemma)**:
For distinct fiber bases `x ≠ y ∈ A_ge1` and every `w ∈ F_x`, `y` has the same adjacency to `w`
and to `x`. -/
lemma killer_lemma_1 {x y w : V}
    (hx : x ∈ C.A_ge1) (hy : y ∈ C.A_ge1) (hxy : x ≠ y) (hw : w ∈ C.fiber x) :
    G.Adj w y ↔ G.Adj x y := by
  by_contra hdiff
  obtain ⟨hwR, hphiw⟩ := C.mem_fiber_iff.mp hw
  obtain ⟨wy, hwyF⟩ := C.fiber_nonempty_of_mem_A_ge1 hy
  obtain ⟨hwyR, hphiwy⟩ := C.mem_fiber_iff.mp hwyF
  have hwwy : w ≠ wy := by
    intro h; subst h
    exact hxy (hphiw.symm.trans hphiwy)
  have hyA : y ∈ C.A := C.A_ge1_subset_A hy
  have hyS0 : y ∉ C.S0 := (C.mem_A_iff y).mp hyA
  have hxA : x ∈ C.A := C.A_ge1_subset_A hx
  -- Form `S' = (S₀ \ {w, wy}) ∪ {y}`, of strictly smaller size than `S₀`.
  let S' : Finset V := insert y ((C.S0.erase w).erase wy)
  have hwS0 : w ∈ C.S0 := C.R_subset_S0 hwR
  have hwy_mem : wy ∈ C.S0.erase w := Finset.mem_erase.mpr ⟨hwwy.symm, C.R_subset_S0 hwyR⟩
  have hy_notmem : y ∉ (C.S0.erase w).erase wy := fun h =>
    hyS0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hS'_card : S'.card < C.S0.card := by
    rw [Finset.card_insert_of_notMem hy_notmem, Finset.card_erase_of_mem hwy_mem,
      Finset.card_erase_of_mem hwS0]
    have hge2 : 2 ≤ C.S0.card := by
      have hsub : ({w, wy} : Finset V) ⊆ C.S0 :=
        Finset.insert_subset hwS0 (Finset.singleton_subset_iff.mpr (C.R_subset_S0 hwyR))
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hwwy] at this
    omega
  -- `S_ess ⊆ S'` since `w, wy ∈ R = S₀ \ S_ess`.
  have hS_ess_sub' : C.S_ess ⊆ S' := by
    intro z hz
    apply Finset.mem_insert_of_mem
    have hzw : z ≠ w := fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ hz)
    have hzwy : z ≠ wy := fun h => (Finset.mem_sdiff.mp hwyR).2 (h ▸ hz)
    exact Finset.mem_erase.mpr ⟨hzwy, Finset.mem_erase.mpr ⟨hzw, C.hS_ess_sub hz⟩⟩
  -- Prove `S'` is a locating set, contradicting minimality of `S₀`.
  have hS'_loc : IsLocating G S' := by
    intro u hu v hv huv
    have hclass : ∀ t, t ∉ S' → t = w ∨ t = wy ∨ (t ∈ C.A ∧ t ≠ y) := by
      intro t ht
      by_cases htw : t = w
      · exact Or.inl htw
      · by_cases htwy : t = wy
        · exact Or.inr (Or.inl htwy)
        · right; right
          have hty : t ≠ y := fun h => ht (h ▸ Finset.mem_insert_self y _)
          refine ⟨?_, hty⟩
          rw [C.mem_A_iff]
          intro htS0
          exact ht (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨htwy, Finset.mem_erase.mpr ⟨htw, htS0⟩⟩))
    -- Helper: every `t ∉ S'` has a unique representative `rep t ∈ A` agreeing with `t` on `S_ess`.
    have hsep_by_ess : ∀ a b : V, a ∈ C.A → b ∈ C.A → a ≠ b →
        (∀ z ∈ C.S_ess, G.Adj u z ↔ G.Adj a z) →
        (∀ z ∈ C.S_ess, G.Adj v z ↔ G.Adj b z) →
        ∃ z ∈ S', G.Adj u z ↔ ¬ G.Adj v z := by
      intro a b ha hb hab hua hvb
      obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 a ha b hb hab
      exact ⟨z, hS_ess_sub' hz, by have := hua z hz; have := hvb z hz; tauto⟩
    rcases hclass u hu with rfl | rfl | ⟨huA, huy⟩ <;>
      rcases hclass v hv with rfl | rfl | ⟨hvA, hvy⟩
    · exact (huv rfl).elim
    · exact hsep_by_ess x y hxA hyA hxy
        (fun z hz => hphiw ▸ C.phi_agree_S_ess hwR hz)
        (fun z hz => hphiwy ▸ C.phi_agree_S_ess hwyR hz)
    · by_cases hvx : v = x
      · subst hvx
        exact ⟨y, Finset.mem_insert_self y _, by tauto⟩
      · exact hsep_by_ess x v hxA hvA (Ne.symm hvx)
          (fun z hz => hphiw ▸ C.phi_agree_S_ess hwR hz) (fun _ _ => Iff.rfl)
    · exact hsep_by_ess y x hyA hxA hxy.symm
        (fun z hz => hphiwy ▸ C.phi_agree_S_ess hwyR hz)
        (fun z hz => hphiw ▸ C.phi_agree_S_ess hwR hz)
    · exact (huv rfl).elim
    · exact hsep_by_ess y v hyA hvA hvy.symm
        (fun z hz => hphiwy ▸ C.phi_agree_S_ess hwyR hz) (fun _ _ => Iff.rfl)
    · by_cases hux : u = x
      · subst hux
        exact ⟨y, Finset.mem_insert_self y _, by tauto⟩
      · exact hsep_by_ess u x huA hxA hux
          (fun _ _ => Iff.rfl) (fun z hz => hphiw ▸ C.phi_agree_S_ess hwR hz)
    · exact hsep_by_ess u y huA hyA huy
        (fun _ _ => Iff.rfl) (fun z hz => hphiwy ▸ C.phi_agree_S_ess hwyR hz)
    · exact hsep_by_ess u v huA hvA huv (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hle := C.hS0_min S' hS'_loc
  omega

/-- Every pair of distinct vertices in a fiber cluster `C_x` is separated by `A₀ = A \ A_ge1`. -/
lemma cluster_separated_by_A0 (htf : IsTwinFree G) {x : V} (hx : x ∈ C.A_ge1) :
    Separates G C.A0 (C.cluster x) := by
  intro u hu v hv huv
  obtain ⟨z, hzu, hzv, hsep⟩ := htf u v huv
  have hz_not_S0 : z ∉ C.S0 := by
    intro hzS0
    have := C.cluster_agree_on_S0 hu hv hzS0 hzu hzv
    tauto
  have hzA : z ∈ C.A := (C.mem_A_iff z).mpr hz_not_S0
  have hz_not_Age1 : z ∉ C.A_ge1 := by
    intro hzAge1
    by_cases hzx : z = x
    · subst hzx
      have := C.cluster_agree_on_x hu hv huv hzu hzv
      tauto
    · have h1 : G.Adj u z ↔ G.Adj x z := by
        rcases Finset.mem_insert.mp hu with rfl | huF
        · rfl
        · exact C.killer_lemma_1 hx hzAge1 (Ne.symm hzx) huF
      have h2 : G.Adj v z ↔ G.Adj x z := by
        rcases Finset.mem_insert.mp hv with rfl | hvF
        · rfl
        · exact C.killer_lemma_1 hx hzAge1 (Ne.symm hzx) hvF
      tauto
  exact ⟨z, Finset.mem_sdiff.mpr ⟨hzA, hz_not_Age1⟩, hsep⟩

/-- The support `U_x ⊆ A₀`: vertices in `A₀` that separate at least one pair in `C_x`. -/
noncomputable def support (x : V) : Finset V :=
  C.A0.filter (fun z => ∃ u ∈ C.cluster x, ∃ v ∈ C.cluster x, G.Adj u z ↔ ¬ G.Adj v z)

lemma support_subset_A0 (x : V) : C.support x ⊆ C.A0 := Finset.filter_subset _ _

lemma cluster_separated_by_support (htf : IsTwinFree G) {x : V} (hx : x ∈ C.A_ge1) :
    Separates G (C.support x) (C.cluster x) := by
  intro u hu v hv huv
  obtain ⟨z, hzA0, hsep⟩ := C.cluster_separated_by_A0 htf hx u hu v hv huv
  exact ⟨z, Finset.mem_filter.mpr ⟨hzA0, u, hu, v, hv, hsep⟩, hsep⟩

lemma mem_support_exists_fiber_diff {x z : V} (hz : z ∈ C.support x) :
    ∃ w ∈ C.fiber x, G.Adj w z ↔ ¬ G.Adj x z := by
  obtain ⟨_, u, hu, v, hv, hsep⟩ := Finset.mem_filter.mp hz
  by_contra hnone
  push Not at hnone
  have h1 : G.Adj u z ↔ G.Adj x z := by
    rcases Finset.mem_insert.mp hu with rfl | huF
    · rfl
    · have := hnone u huF; tauto
  have h2 : G.Adj v z ↔ G.Adj x z := by
    rcases Finset.mem_insert.mp hv with rfl | hvF
    · rfl
    · have := hnone v hvF; tauto
  tauto

/-- **Killer Lemma 2 (Disjoint Supports)**:
The separating supports `U_x ⊆ A₀` of distinct fibers `x ≠ y ∈ A_ge1` are pairwise disjoint. -/
lemma support_disjoint {x y : V} (hx : x ∈ C.A_ge1) (hy : y ∈ C.A_ge1) (hxy : x ≠ y) :
    Disjoint (C.support x) (C.support y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨wx, hwxF, hdiffx⟩ := C.mem_support_exists_fiber_diff hzx
  obtain ⟨wy, hwyF, hdiffy⟩ := C.mem_support_exists_fiber_diff hzy
  obtain ⟨hwxR, hphix⟩ := C.mem_fiber_iff.mp hwxF
  obtain ⟨hwyR, hphiy⟩ := C.mem_fiber_iff.mp hwyF
  have hwxwy : wx ≠ wy := fun h => hxy (hphix.symm.trans (h ▸ hphiy))
  have hzA0 : z ∈ C.A0 := C.support_subset_A0 x hzx
  have hzA : z ∈ C.A := C.A0_subset_A hzA0
  have hzS0 : z ∉ C.S0 := (C.mem_A_iff z).mp hzA
  have hxA : x ∈ C.A := C.A_ge1_subset_A hx
  have hyA : y ∈ C.A := C.A_ge1_subset_A hy
  -- Swap `S' = (S₀ \ {wx, wy}) ∪ {z}` of strictly smaller cardinality.
  let S' : Finset V := insert z ((C.S0.erase wx).erase wy)
  have hwxS0 : wx ∈ C.S0 := C.R_subset_S0 hwxR
  have hwy_mem : wy ∈ C.S0.erase wx := Finset.mem_erase.mpr ⟨hwxwy.symm, C.R_subset_S0 hwyR⟩
  have hz_notmem : z ∉ (C.S0.erase wx).erase wy := fun h =>
    hzS0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hS'_card : S'.card < C.S0.card := by
    rw [Finset.card_insert_of_notMem hz_notmem, Finset.card_erase_of_mem hwy_mem,
      Finset.card_erase_of_mem hwxS0]
    have hge2 : 2 ≤ C.S0.card := by
      have hsub : ({wx, wy} : Finset V) ⊆ C.S0 :=
        Finset.insert_subset hwxS0 (Finset.singleton_subset_iff.mpr (C.R_subset_S0 hwyR))
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hwxwy] at this
    omega
  have hS_ess_sub' : C.S_ess ⊆ S' := by
    intro t ht
    apply Finset.mem_insert_of_mem
    have ht1 : t ≠ wx := fun h => (Finset.mem_sdiff.mp hwxR).2 (h ▸ ht)
    have ht2 : t ≠ wy := fun h => (Finset.mem_sdiff.mp hwyR).2 (h ▸ ht)
    exact Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, C.hS_ess_sub ht⟩⟩
  have hS'_loc : IsLocating G S' := by
    intro u hu v hv huv
    have hclass : ∀ t, t ∉ S' → t = wx ∨ t = wy ∨ (t ∈ C.A ∧ t ≠ z) := by
      intro t ht
      by_cases h1 : t = wx
      · exact Or.inl h1
      · by_cases h2 : t = wy
        · exact Or.inr (Or.inl h2)
        · right; right
          have htz : t ≠ z := fun h => ht (h ▸ Finset.mem_insert_self z _)
          refine ⟨?_, htz⟩
          rw [C.mem_A_iff]
          intro htS0
          exact ht (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨h2, Finset.mem_erase.mpr ⟨h1, htS0⟩⟩))
    have hsep_by_ess : ∀ a b : V, a ∈ C.A → b ∈ C.A → a ≠ b →
        (∀ t ∈ C.S_ess, G.Adj u t ↔ G.Adj a t) →
        (∀ t ∈ C.S_ess, G.Adj v t ↔ G.Adj b t) →
        ∃ t ∈ S', G.Adj u t ↔ ¬ G.Adj v t := by
      intro a b ha hb hab hua hvb
      obtain ⟨t, ht, hsep⟩ := C.hS_ess_min.1 a ha b hb hab
      exact ⟨t, hS_ess_sub' ht, (hua t ht).trans (hsep.trans (not_congr (hvb t ht).symm))⟩
    have hdiffx_sym : G.Adj x z ↔ ¬ G.Adj wx z := by
      rw [iff_not_comm]; exact hdiffx
    have hdiffy_sym : G.Adj y z ↔ ¬ G.Adj wy z := by
      rw [iff_not_comm]; exact hdiffy
    have hwx_ess : ∀ t ∈ C.S_ess, G.Adj wx t ↔ G.Adj x t :=
      fun t ht => hphix ▸ C.phi_agree_S_ess hwxR ht
    have hwy_ess : ∀ t ∈ C.S_ess, G.Adj wy t ↔ G.Adj y t :=
      fun t ht => hphiy ▸ C.phi_agree_S_ess hwyR ht
    rcases hclass u hu with rfl | rfl | ⟨huA, _⟩
    · rcases hclass v hv with rfl | rfl | ⟨hvA, _⟩
      · exact (huv rfl).elim
      · exact hsep_by_ess x y hxA hyA hxy hwx_ess hwy_ess
      · by_cases hvx : v = x
        · subst hvx; exact ⟨z, Finset.mem_insert_self z _, hdiffx⟩
        · exact hsep_by_ess x v hxA hvA (Ne.symm hvx) hwx_ess (fun _ _ => Iff.rfl)
    · rcases hclass v hv with rfl | rfl | ⟨hvA, _⟩
      · exact hsep_by_ess y x hyA hxA hxy.symm hwy_ess hwx_ess
      · exact (huv rfl).elim
      · by_cases hvy : v = y
        · subst hvy; exact ⟨z, Finset.mem_insert_self z _, hdiffy⟩
        · exact hsep_by_ess y v hyA hvA (Ne.symm hvy) hwy_ess (fun _ _ => Iff.rfl)
    · rcases hclass v hv with rfl | rfl | ⟨hvA, _⟩
      · by_cases hux : u = x
        · subst hux; exact ⟨z, Finset.mem_insert_self z _, hdiffx_sym⟩
        · exact hsep_by_ess u x huA hxA hux (fun _ _ => Iff.rfl) hwx_ess
      · by_cases huy : u = y
        · subst huy; exact ⟨z, Finset.mem_insert_self z _, hdiffy_sym⟩
        · exact hsep_by_ess u y huA hyA huy (fun _ _ => Iff.rfl) hwy_ess
      · exact hsep_by_ess u v huA hvA huv (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hle := C.hS0_min S' hS'_loc
  omega

/-- Every minimal separating set `Ux ⊆ U_x` of `C_x` has cardinality **exactly** `|F_x|`. -/
lemma card_minimal_sep_cluster_eq {x : V} (hx : x ∈ C.A_ge1) {Ux : Finset V}
    (hUx_sub : Ux ⊆ C.support x) (hUx_min : IsMinimalSeparating G Ux (C.cluster x)) :
    Ux.card = (C.fiber x).card := by
  have hxA : x ∈ C.A := C.A_ge1_subset_A hx
  -- Upper bound `|Ux| ≤ |F_x|` from Bondy's Theorem on `C_x = insert x F_x`.
  have hle : Ux.card ≤ (C.fiber x).card := by
    have hne : (C.cluster x).Nonempty := ⟨x, Finset.mem_insert_self x _⟩
    have hb := card_add_one_le_of_minimal_separating G hUx_min hne
    rw [cluster, Finset.card_insert_of_notMem (C.notMem_fiber_of_mem_A hxA)] at hb
    omega
  -- Lower bound `|F_x| ≤ |Ux|` by swapping `S' = (S₀ \ F_x) ∪ Ux`.
  have hge : (C.fiber x).card ≤ Ux.card := by
    let S' : Finset V := (C.S0 \ C.fiber x) ∪ Ux
    have hS_ess_sub' : C.S_ess ⊆ S' := by
      intro t ht
      apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨C.hS_ess_sub ht, ?_⟩
      intro htF
      exact (Finset.mem_sdiff.mp (C.fiber_subset_R x htF)).2 ht
    have hUx_sub_A : Ux ⊆ C.A := hUx_sub.trans ((C.support_subset_A0 x).trans C.A0_subset_A)
    have hdisj : Disjoint (C.S0 \ C.fiber x) Ux := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (C.mem_A_iff t).mp (hUx_sub_A ht2) (Finset.mem_sdiff.mp ht1).1
    have hS'_loc : IsLocating G S' := by
      intro u hu v hv huv
      have hclass : ∀ t, t ∉ S' → t ∈ C.fiber x ∨ (t ∈ C.A ∧ t ∉ Ux) := by
        intro t ht
        by_cases htS0 : t ∈ C.S0
        · left
          by_contra htF
          exact ht (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨htS0, htF⟩))
        · right
          refine ⟨(C.mem_A_iff t).mpr htS0, fun htU => ht (Finset.mem_union_right _ htU)⟩
      rcases hclass u hu with huF | ⟨huA, _⟩ <;>
        rcases hclass v hv with hvF | ⟨hvA, _⟩
      · obtain ⟨z, hz, hsep⟩ := hUx_min.1 u (Finset.mem_insert_of_mem huF)
          v (Finset.mem_insert_of_mem hvF) huv
        exact ⟨z, Finset.mem_union_right _ hz, hsep⟩
      · by_cases hvx : v = x
        · subst hvx
          obtain ⟨z, hz, hsep⟩ := hUx_min.1 u (Finset.mem_insert_of_mem huF)
            v (Finset.mem_insert_self v _) huv
          exact ⟨z, Finset.mem_union_right _ hz, hsep⟩
        · obtain ⟨huR, hphiu⟩ := C.mem_fiber_iff.mp huF
          obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 x hxA v hvA (Ne.symm hvx)
          have hagree := hphiu ▸ C.phi_agree_S_ess huR hz
          exact ⟨z, hS_ess_sub' hz, by tauto⟩
      · by_cases hux : u = x
        · subst hux
          obtain ⟨z, hz, hsep⟩ := hUx_min.1 u (Finset.mem_insert_self u _)
            v (Finset.mem_insert_of_mem hvF) huv
          exact ⟨z, Finset.mem_union_right _ hz, hsep⟩
        · obtain ⟨hvR, hphiv⟩ := C.mem_fiber_iff.mp hvF
          obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 u huA x hxA hux
          have hagree := hphiv ▸ C.phi_agree_S_ess hvR hz
          exact ⟨z, hS_ess_sub' hz, by tauto⟩
      · obtain ⟨z, hz, hsep⟩ := C.hS_ess_min.1 u huA v hvA huv
        exact ⟨z, hS_ess_sub' hz, hsep⟩
    have hcard_S' : S'.card = (C.S0 \ C.fiber x).card + Ux.card :=
      Finset.card_union_of_disjoint hdisj
    have hcard_S0 : (C.S0 \ C.fiber x).card + (C.fiber x).card = C.S0.card :=
      Finset.card_sdiff_add_card_eq_card (C.fiber_subset_S0 x)
    have hmin := C.hS0_min S' hS'_loc
    omega
  omega

/-- Existence of the disjoint union `U' = ⋃_{x ∈ A_ge1} U'_x ⊆ A₀` of cardinality `|R|`,
separating every fiber cluster `C_x`, such that every vertex of `U'` has a neighbor in `G`. -/
lemma exists_U_prime (htf : IsTwinFree G) :
    ∃ U' : Finset V,
      U' ⊆ C.A0 ∧
      U'.card = C.R.card ∧
      (∀ x ∈ C.A_ge1, Separates G U' (C.cluster x)) ∧
      (∀ u ∈ U', ∃ v : V, G.Adj u v) := by
  have hex : ∀ x ∈ C.A_ge1, ∃ Ux ⊆ C.support x, IsMinimalSeparating G Ux (C.cluster x) :=
    fun x hx => exists_minimal_separating G (C.cluster_separated_by_support htf hx)
  let Ux : V → Finset V := fun x =>
    if hx : x ∈ C.A_ge1 then Classical.choose (hex x hx) else ∅
  have hUx_sub : ∀ x ∈ C.A_ge1, Ux x ⊆ C.support x := fun x hx => by
    simp only [Ux, hx, dite_true]
    exact (Classical.choose_spec (hex x hx)).1
  have hUx_min : ∀ x ∈ C.A_ge1, IsMinimalSeparating G (Ux x) (C.cluster x) := fun x hx => by
    simp only [Ux, hx, dite_true]
    exact (Classical.choose_spec (hex x hx)).2
  let U' : Finset V := C.A_ge1.biUnion Ux
  have hU'_sub_A0 : U' ⊆ C.A0 := by
    intro u hu
    obtain ⟨x, hx, huUx⟩ := Finset.mem_biUnion.mp hu
    exact C.support_subset_A0 x (hUx_sub x hx huUx)
  have hpw : Set.PairwiseDisjoint (C.A_ge1 : Set V) Ux := by
    intro x hx y hy hxy
    exact (C.support_disjoint hx hy hxy).mono (hUx_sub x hx) (hUx_sub y hy)
  have hU'_card : U'.card = C.R.card := by
    rw [Finset.card_biUnion hpw]
    have hsum_eq : ∑ x ∈ C.A_ge1, (Ux x).card = ∑ x ∈ C.A_ge1, (C.fiber x).card :=
      Finset.sum_congr rfl (fun x hx => C.card_minimal_sep_cluster_eq hx (hUx_sub x hx) (hUx_min x hx))
    rw [hsum_eq]
    -- `R` is the disjoint union of its fibers `F_x` over `x ∈ A_ge1`.
    have hR_biUnion : C.R = C.A_ge1.biUnion C.fiber := by
      ext w
      simp only [Finset.mem_biUnion, C.mem_fiber_iff]
      constructor
      · intro hw
        exact ⟨C.phi w, Finset.mem_image_of_mem C.phi hw, hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩
        exact hw
    have hpwF : Set.PairwiseDisjoint (C.A_ge1 : Set V) C.fiber := by
      intro x _ y _ hxy
      change Disjoint (C.fiber x) (C.fiber y)
      rw [Finset.disjoint_left]
      intro w hwx hwy
      exact hxy ((C.mem_fiber_iff.mp hwx).2.symm.trans (C.mem_fiber_iff.mp hwy).2)
    conv_rhs => rw [hR_biUnion, Finset.card_biUnion hpwF]
  have hsep : ∀ x ∈ C.A_ge1, Separates G U' (C.cluster x) := fun x hx =>
    (hUx_min x hx).1.mono (Finset.subset_biUnion_of_mem Ux hx)
  have hdeg : ∀ u ∈ U', ∃ v : V, G.Adj u v := by
    intro u hu
    obtain ⟨x, hx, huUx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨_, a, _, b, _, hdiff⟩ := Finset.mem_filter.mp (hUx_sub x hx huUx)
    by_cases hau : G.Adj a u
    · exact ⟨a, hau.symm⟩
    · exact ⟨b, (by tauto : G.Adj b u).symm⟩
  exact ⟨U', hU'_sub_A0, hU'_card, hsep, hdeg⟩

end MinLocCore

end FiberStructure

end TwinFreeLocationDomination
