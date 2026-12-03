import TwinFreeLocationDomination.Defs

/-!
# Combinatorial Tools: Bondy's Minimal Separating Set Theorem and Ore's Domination Theorem

This file proves two self-contained, elementary combinatorial theorems:
1. `card_add_one_le_of_minimal_separating` (**Bondy's Theorem for minimal separating sets**):
   If `S` is an inclusion-minimal separating set of a nonempty finset `A`, then `|S| + 1 ≤ |A|`.
2. `exists_dominating_half` (**Ore's Domination Theorem**):
   Any finite undirected graph without isolated vertices has a dominating set of size at most
   half the number of vertices (`2 * |T| ≤ |W|`).
-/

namespace TwinFreeLocationDomination

variable {V : Type*}

private lemma card_image_lt_of_collision {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} (f : α → β) {a₁ a₂ : α}
    (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hne : a₁ ≠ a₂) (heq : f a₁ = f a₂) :
    (s.image f).card < s.card := by
  have hsub : s.image f ⊆ (s.erase a₁).image f := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : a = a₁
    · subst h
      exact Finset.mem_image.mpr ⟨a₂, Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩, heq.symm⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, rfl⟩
  have hle : (s.image f).card ≤ (s.erase a₁).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlt : (s.erase a₁).card < s.card := Finset.card_erase_lt_of_mem ha₁
  exact lt_of_le_of_lt hle hlt

/-- **Bondy's Theorem for Minimal Separating Sets**:
If `S` is an inclusion-minimal separating set of a nonempty finset `A`, then `|S| + 1 ≤ |A|`. -/
theorem card_add_one_le_of_minimal_separating
    (G : SimpleGraph V) {S A : Finset V}
    (hmin : IsMinimalSeparating G S A) (hA : A.Nonempty) :
    S.card + 1 ≤ A.card := by
  classical
  -- Signature of a vertex `u` on a test set `T`: its neighborhood in `T`.
  let sig : Finset V → V → Finset V := fun T u => T.filter (fun z => G.Adj u z)
  -- For any `T ⊆ S`, adding each vertex of `T` strictly increases the number of distinct
  -- signatures of `A` on `T`.
  have hstep : ∀ T : Finset V, T ⊆ S → T.card + 1 ≤ (A.image (sig T)).card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨a, ha⟩ := hA
      have hne : (A.image (sig ∅)).Nonempty := ⟨sig ∅ a, Finset.mem_image_of_mem _ ha⟩
      simpa using Finset.card_pos.mpr hne
    | @insert x T hxT ih =>
      intro hsub
      have hTsub : T ⊆ S := (Finset.subset_insert x T).trans hsub
      have hxS : x ∈ S := hsub (Finset.mem_insert_self x T)
      have hIH : T.card + 1 ≤ (A.image (sig T)).card := ih hTsub
      -- Projection `B ↦ B.erase x` maps `A.image (sig (insert x T))` onto `A.image (sig T)`.
      have himg : (A.image (sig (insert x T))).image (fun B => B.erase x) = A.image (sig T) := by
        rw [Finset.image_image]
        apply Finset.image_congr
        intro a _
        ext z
        simp only [Function.comp_apply, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_insert, sig]
        constructor
        · rintro ⟨hzx, rfl | hzT, hadj⟩
          · exact (hzx rfl).elim
          · exact ⟨hzT, hadj⟩
        · rintro ⟨hzT, hadj⟩
          exact ⟨fun h => hxT (h ▸ hzT), Or.inr hzT, hadj⟩
      -- By minimality of `S`, `x` has a private pair `{u, v} ⊆ A` agreeing on `T ⊆ S.erase x`
      -- and differing on `x`.
      obtain ⟨u, hu, v, hv, _, hagree, hsep⟩ := hmin.exists_private_pair hxS
      have hsig_ne : sig (insert x T) u ≠ sig (insert x T) v := by
        intro hEq
        have hxmem : x ∈ sig (insert x T) u ↔ x ∈ sig (insert x T) v := by rw [hEq]
        simp only [sig, Finset.mem_filter, Finset.mem_insert_self, true_and] at hxmem
        tauto
      have herase_eq : (sig (insert x T) u).erase x = (sig (insert x T) v).erase x := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, sig]
        constructor
        · rintro ⟨hzx, rfl | hzT, hadj⟩
          · exact (hzx rfl).elim
          · have hzS : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hzx, hTsub hzT⟩
            exact ⟨hzx, Or.inr hzT, (hagree z hzS).mp hadj⟩
        · rintro ⟨hzx, rfl | hzT, hadj⟩
          · exact (hzx rfl).elim
          · have hzS : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hzx, hTsub hzT⟩
            exact ⟨hzx, Or.inr hzT, (hagree z hzS).mpr hadj⟩
      have hlt : (A.image (sig T)).card < (A.image (sig (insert x T))).card := by
        rw [← himg]
        exact card_image_lt_of_collision (fun B => B.erase x)
          (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv) hsig_ne herase_eq
      rw [Finset.card_insert_of_notMem hxT]
      omega
  have h1 := hstep S Finset.Subset.rfl
  exact h1.trans Finset.card_image_le

/-- **Ore's Domination Theorem (1962)**:
If `R` is a symmetric, irreflexive relation on a finite set `W` in which every vertex has at
least one neighbor in `W`, then there exists a dominating subset `T ⊆ W` with `2 * |T| ≤ |W|`. -/
theorem exists_dominating_half
    {W : Finset V} {R : V → V → Prop}
    (hsym : ∀ u ∈ W, ∀ v ∈ W, R u v → R v u)
    (hirrefl : ∀ u ∈ W, ¬ R u u)
    (hnoiso : ∀ u ∈ W, ∃ v ∈ W, R u v) :
    ∃ T ⊆ W, 2 * T.card ≤ W.card ∧ ∀ u ∈ W, u ∉ T → ∃ t ∈ T, R u t := by
  classical
  -- Consider all independent subsets of `W` under `R`.
  let indeps : Finset (Finset V) :=
    W.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ R u v)
  have hne : indeps.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset W), ?_⟩⟩
    intro u hu
    exact (Finset.notMem_empty u hu).elim
  -- Choose a maximum-cardinality independent set `I ⊆ W`.
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indeps Finset.card hne
  obtain ⟨hI_pow, hI_indep⟩ := Finset.mem_filter.mp hI_mem
  have hI_sub : I ⊆ W := Finset.mem_powerset.mp hI_pow
  -- `I` is dominating: every `u ∈ W \ I` has a neighbor in `I` by maximality of `I`.
  have hI_dom : ∀ u ∈ W, u ∉ I → ∃ t ∈ I, R u t := by
    intro u huW huI
    by_contra hnone
    push Not at hnone
    have hI'_indep : ∀ a ∈ insert u I, ∀ b ∈ insert u I, ¬ R a b := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haI
      · rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact hirrefl _ huW
        · exact hnone b hbI
      · rcases Finset.mem_insert.mp hb with rfl | hbI
        · intro hR
          exact hnone a haI (hsym a (hI_sub haI) b huW hR)
        · exact hI_indep a haI b hbI
    have hI'_mem : insert u I ∈ indeps :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huW hI_sub), hI'_indep⟩
    have hle := hI_max (insert u I) hI'_mem
    rw [Finset.card_insert_of_notMem huI] at hle
    omega
  -- `W \ I` is also dominating: every `u ∈ I` has a neighbor in `W`, which cannot lie in `I`.
  have hC_dom : ∀ u ∈ W, u ∉ W \ I → ∃ t ∈ W \ I, R u t := by
    intro u huW huC
    have huI : u ∈ I := by
      by_contra hnot
      exact huC (Finset.mem_sdiff.mpr ⟨huW, hnot⟩)
    obtain ⟨v, hvW, huv⟩ := hnoiso u (hI_sub huI)
    have hvI : v ∉ I := fun hv => hI_indep u huI v hv huv
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvW, hvI⟩, huv⟩
  have hsum : (W \ I).card + I.card = W.card := Finset.card_sdiff_add_card_eq_card hI_sub
  by_cases hle : 2 * I.card ≤ W.card
  · exact ⟨I, hI_sub, hle, hI_dom⟩
  · exact ⟨W \ I, Finset.sdiff_subset, by omega, hC_dom⟩

end TwinFreeLocationDomination
