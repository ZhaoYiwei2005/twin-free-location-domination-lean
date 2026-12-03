import TwinFreeLocationDomination.Structure

/-!
# Main Bounds: $L(G) \le \lfloor (3n - 2) / 5 \rfloor$ and $\gamma_L(G) \le \lfloor 3n / 5 \rfloor$

This file completes the proof of the new upper bounds for twin-free graphs:
1. **No-Collision Lemma (`MinLocCore.exists_S_need_locating`)**:
   Using the separator symmetry lemma and Ore's domination theorem, we show that the set `E''₁`
   of vertices in `E'' = S_ess \ S_need` colliding with `R` on `A ∪ S_need` is empty, so
   `A ∪ S_need` is always a locating set of `G`.
2. **Theorem A (`five_mul_locatingNumber_le`)**:
   Every twin-free graph `G` on `n ≥ 1` vertices satisfies `5 * L(G) ≤ 3 * n - 2`, i.e.,
   $$L(G) \le \left\lfloor \frac{3n - 2}{5} \right\rfloor.$$
3. **Theorem B (`five_mul_locatingDominationNumber_le`)**:
   Every twin-free graph `G` on `n` vertices without isolated vertices satisfies
   `5 * γ_L(G) ≤ 3 * n`, i.e.,
   $$\gamma_L(G) \le \left\lfloor \frac{3n}{5} \right\rfloor,$$
   strictly improving the $\lceil 5n / 8 \rceil$ bound of Bousquet et al. (*Discrete Math.*, 2025)
   for every $n \ge 1$.
4. **Theorem C (`five_mul_locatingDominationNumber_le_all_twinFree`)**:
   Every twin-free graph `G` on `n` vertices (possibly containing an isolated vertex) satisfies
   `5 * γ_L(G) ≤ 3 * n + 2`, i.e., $\gamma_L(G) \le \lfloor (3n + 2) / 5 \rfloor$.
-/

namespace TwinFreeLocationDomination

section MasterLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace MinLocCore

open Classical

variable {G : SimpleGraph V} (C : MinLocCore G)

/-- **Master Structural Theorem (`E''₁ = ∅` and `A ∪ S_need` is locating)**:
When `R = S₀ \ S_ess` is nonempty, there exist `U' ⊆ A₀` of size `|R|` (containing no isolated
vertices) and a minimal separating subset `S_need ⊆ S_ess` of `A \ U'` such that
`A ∪ S_need` is a locating set of `G`. -/
theorem exists_S_need_locating (htf : IsTwinFree G) :
    ∃ (U' S_need : Finset V),
      U' ⊆ C.A0 ∧
      U'.card = C.R.card ∧
      (∀ u ∈ U', ∃ v : V, G.Adj u v) ∧
      S_need ⊆ C.S_ess ∧
      IsMinimalSeparating G S_need (C.A \ U') ∧
      IsLocating G (C.A ∪ S_need) := by
  -- Step 1: Obtain `U' ⊆ A₀` with `|U'| = |R|`, separating each fiber cluster `C_x`.
  obtain ⟨U', hU'_sub_A0, hU'_card, hU'_sep, hU'_deg⟩ := C.exists_U_prime htf
  have hU'_sub_A : U' ⊆ C.A := hU'_sub_A0.trans C.A0_subset_A
  let A_rem : Finset V := C.A \ U'
  have hAge1_sub_Arem : C.A_ge1 ⊆ A_rem := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨C.A_ge1_subset_A hx, fun hxU => ?_⟩
    exact (Finset.mem_sdiff.mp (hU'_sub_A0 hxU)).2 hx
  -- Step 2: Pick a minimal subset `S_need ⊆ S_ess` separating `A_rem = A \ U'`.
  obtain ⟨S_need, hS_need_sub, hS_need_min⟩ :=
    exists_minimal_separating G (C.hS_ess_min.1.subset_right (Finset.sdiff_subset : A_rem ⊆ C.A))
  let Edd : Finset V := C.S_ess \ S_need
  -- Step 3: `U' ∪ S_need` separates all of `A_rem ∪ R`.
  have hbase_sep : Separates G (U' ∪ S_need) (A_rem ∪ C.R) := by
    intro u hu v hv huv
    have hsep_R_Arem : ∀ w ∈ C.R, ∀ a ∈ A_rem,
        ∃ z ∈ U' ∪ S_need, G.Adj w z ↔ ¬ G.Adj a z := by
      intro w hwR a ha
      have hphi_mem : C.phi w ∈ C.A_ge1 := Finset.mem_image_of_mem C.phi hwR
      by_cases ha_eq : a = C.phi w
      · subst ha_eq
        have hwC : w ∈ C.cluster (C.phi w) :=
          Finset.mem_insert_of_mem (C.mem_fiber_iff.mpr ⟨hwR, rfl⟩)
        have hne : w ≠ C.phi w := fun h =>
          (C.mem_A_iff (C.phi w)).mp (C.phi_mem_A hwR) (h ▸ C.R_subset_S0 hwR)
        obtain ⟨z, hz, hsep⟩ := hU'_sep (C.phi w) hphi_mem w hwC (C.phi w)
          (Finset.mem_insert_self _ _) hne
        exact ⟨z, Finset.mem_union_left _ hz, hsep⟩
      · obtain ⟨z, hz, hsep⟩ :=
          hS_need_min.1 (C.phi w) (hAge1_sub_Arem hphi_mem) a ha (Ne.symm ha_eq)
        have hagree := C.phi_agree_S_ess hwR (hS_need_sub hz)
        exact ⟨z, Finset.mem_union_right _ hz, hagree.trans hsep⟩
    rcases Finset.mem_union.mp hu with huA | huR <;>
      rcases Finset.mem_union.mp hv with hvA | hvR
    · obtain ⟨z, hz, hsep⟩ := hS_need_min.1 u huA v hvA huv
      exact ⟨z, Finset.mem_union_right _ hz, hsep⟩
    · obtain ⟨z, hz, hsep⟩ := hsep_R_Arem v hvR u huA
      exact ⟨z, hz, by rw [iff_not_comm]; exact hsep⟩
    · exact hsep_R_Arem u huR v hvA
    · have hphiu_mem : C.phi u ∈ C.A_ge1 := Finset.mem_image_of_mem C.phi huR
      have hphiv_mem : C.phi v ∈ C.A_ge1 := Finset.mem_image_of_mem C.phi hvR
      by_cases hphi_eq : C.phi u = C.phi v
      · have huC : u ∈ C.cluster (C.phi u) :=
          Finset.mem_insert_of_mem (C.mem_fiber_iff.mpr ⟨huR, rfl⟩)
        have hvC : v ∈ C.cluster (C.phi u) :=
          Finset.mem_insert_of_mem (C.mem_fiber_iff.mpr ⟨hvR, hphi_eq.symm⟩)
        obtain ⟨z, hz, hsep⟩ := hU'_sep (C.phi u) hphiu_mem u huC v hvC huv
        exact ⟨z, Finset.mem_union_left _ hz, hsep⟩
      · obtain ⟨z, hz, hsep⟩ := hS_need_min.1 (C.phi u) (hAge1_sub_Arem hphiu_mem)
          (C.phi v) (hAge1_sub_Arem hphiv_mem) hphi_eq
        have h1 := C.phi_agree_S_ess huR (hS_need_sub hz)
        have h2 := C.phi_agree_S_ess hvR (hS_need_sub hz)
        exact ⟨z, Finset.mem_union_right _ hz, h1.trans (hsep.trans (not_congr h2.symm))⟩
  -- Step 4: Partition `E'' = E₁ ∪ E₂` according to collisions with `R` on `A ∪ S_need`.
  let collides : V → V → Prop := fun v w => ∀ z ∈ C.A ∪ S_need, G.Adj v z ↔ G.Adj w z
  let E1 : Finset V := Edd.filter (fun v => ∃ w ∈ C.R, collides v w)
  let E2 : Finset V := Edd \ E1
  let wOf : V → V := fun v =>
    if hv : v ∈ E1 then Classical.choose (Finset.mem_filter.mp hv).2 else v
  have hwOf_mem : ∀ v ∈ E1, wOf v ∈ C.R := fun v hv => by
    simp only [wOf, hv, dite_true]
    exact (Classical.choose_spec (Finset.mem_filter.mp hv).2).1
  have hwOf_col : ∀ v ∈ E1, collides v (wOf v) := fun v hv => by
    simp only [wOf, hv, dite_true]
    exact (Classical.choose_spec (Finset.mem_filter.mp hv).2).2
  have hE1_sub_Edd : E1 ⊆ Edd := Finset.filter_subset _ _
  have hEdd_sub_ess : Edd ⊆ C.S_ess := Finset.sdiff_subset
  have hE1_sub_ess : E1 ⊆ C.S_ess := hE1_sub_Edd.trans hEdd_sub_ess
  -- `wOf` is injective on `E₁` (distinct vertices of `S_ess` differ on `A`).
  have hwOf_inj : ∀ u ∈ E1, ∀ v ∈ E1, u ≠ v → wOf u ≠ wOf v := by
    intro u hu v hv huv hEq
    obtain ⟨a, ha, hdiff⟩ := C.hS_ess_min.ne_on_target (hE1_sub_ess hu) (hE1_sub_ess hv) huv
    have h1 := hwOf_col u hu a (Finset.mem_union_left _ ha)
    have h2 := hwOf_col v hv a (Finset.mem_union_left _ ha)
    rw [hEq] at h1
    have heq_uv : G.Adj u a ↔ G.Adj v a := h1.trans h2.symm
    exact iff_not_self (heq_uv.symm.trans hdiff)
  -- Step 5 (Audit 8): Every `v ∈ E₁` is separated from `wOf v` by some `z ∈ E'' \ {v}`.
  have hsep_in_Edd : ∀ v ∈ E1, ∃ z ∈ Edd, z ≠ v ∧ (G.Adj v z ↔ ¬ G.Adj (wOf v) z) := by
    intro v hv
    have hv_ess : v ∈ C.S_ess := hE1_sub_ess hv
    have hwR : wOf v ∈ C.R := hwOf_mem v hv
    have hvw : v ≠ wOf v := fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ hv_ess)
    obtain ⟨z, hzv, hzw, hsep⟩ := htf v (wOf v) hvw
    have hz_not_AS : z ∉ C.A ∪ S_need := fun hz =>
      iff_not_self ((hwOf_col v hv z hz).symm.trans hsep)
    have hz_not_A : z ∉ C.A := fun hz => hz_not_AS (Finset.mem_union_left _ hz)
    have hz_not_Sneed : z ∉ S_need := fun hz => hz_not_AS (Finset.mem_union_right _ hz)
    have hzS0 : z ∈ C.S0 := by
      by_contra hnot
      exact hz_not_A ((C.mem_A_iff z).mpr hnot)
    have hz_not_R : z ∉ C.R := by
      intro hzR
      have h1 : G.Adj z v ↔ G.Adj (C.phi z) v :=
        C.phi_agree hzR (Finset.mem_erase.mpr ⟨hzv.symm, C.hS_ess_sub hv_ess⟩)
      have h2 : G.Adj z (wOf v) ↔ G.Adj (C.phi z) (wOf v) :=
        C.phi_agree hzR (Finset.mem_erase.mpr ⟨hzw.symm, C.R_subset_S0 hwR⟩)
      have h3 : G.Adj v (C.phi z) ↔ G.Adj (wOf v) (C.phi z) :=
        hwOf_col v hv (C.phi z) (Finset.mem_union_left _ (C.phi_mem_A hzR))
      have heq_z : G.Adj v z ↔ G.Adj (wOf v) z :=
        (G.adj_comm v z).trans (h1.trans ((G.adj_comm _ _).trans
          (h3.trans ((G.adj_comm _ _).trans (h2.symm.trans (G.adj_comm z (wOf v)))))))
      exact iff_not_self (heq_z.symm.trans hsep)
    have hz_ess : z ∈ C.S_ess := by
      by_contra hnot
      exact hz_not_R (Finset.mem_sdiff.mpr ⟨hzS0, hnot⟩)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz_ess, hz_not_Sneed⟩, hzv, hsep⟩
  -- Step 6 (Audit 9): The separator relation `Rel` on `E₁` is symmetric and irreflexive!
  let Rel : V → V → Prop := fun u v => u ≠ v ∧ (G.Adj u v ↔ ¬ G.Adj (wOf u) v)
  have hRel_symm : ∀ u ∈ E1, ∀ v ∈ E1, Rel u v → Rel v u := by
    intro u hu v hv ⟨huv, hsep⟩
    refine ⟨huv.symm, ?_⟩
    have hwuR : wOf u ∈ C.R := hwOf_mem u hu
    have hwvR : wOf v ∈ C.R := hwOf_mem v hv
    have hxuA : C.phi (wOf u) ∈ C.A := C.phi_mem_A hwuR
    have hxvA : C.phi (wOf v) ∈ C.A := C.phi_mem_A hwvR
    -- Express `G.Adj (wOf u) v` as `G.Adj (wOf v) (C.phi (wOf u))` and vice versa.
    have h1 : G.Adj (wOf u) v ↔ G.Adj (C.phi (wOf u)) v :=
      C.phi_agree_S_ess hwuR (hE1_sub_ess hv)
    have h2 : G.Adj (C.phi (wOf u)) v ↔ G.Adj (C.phi (wOf u)) (wOf v) := by
      rw [G.adj_comm (C.phi (wOf u)) v, G.adj_comm (C.phi (wOf u)) (wOf v)]
      exact hwOf_col v hv (C.phi (wOf u)) (Finset.mem_union_left _ hxuA)
    have h3 : G.Adj (wOf v) u ↔ G.Adj (C.phi (wOf v)) u :=
      C.phi_agree_S_ess hwvR (hE1_sub_ess hu)
    have h4 : G.Adj (C.phi (wOf v)) u ↔ G.Adj (C.phi (wOf v)) (wOf u) := by
      rw [G.adj_comm (C.phi (wOf v)) u, G.adj_comm (C.phi (wOf v)) (wOf u)]
      exact hwOf_col u hu (C.phi (wOf v)) (Finset.mem_union_left _ hxvA)
    -- Show `G.Adj (C.phi (wOf u)) (wOf v) ↔ G.Adj (C.phi (wOf v)) (wOf u)` by same/diff fiber!
    have hcross : G.Adj (C.phi (wOf u)) (wOf v) ↔ G.Adj (C.phi (wOf v)) (wOf u) := by
      by_cases hfeq : C.phi (wOf u) = C.phi (wOf v)
      · have hwuF : wOf u ∈ C.fiber (C.phi (wOf u)) := C.mem_fiber_iff.mpr ⟨hwuR, rfl⟩
        have hwvF : wOf v ∈ C.fiber (C.phi (wOf u)) := C.mem_fiber_iff.mpr ⟨hwvR, hfeq.symm⟩
        have hne_w : wOf u ≠ wOf v := hwOf_inj u hu v hv huv
        have heq := (C.fiber_clique_or_indep hwuF hwvF hne_w).2
        rw [← hfeq, G.adj_comm (C.phi (wOf u)) (wOf v), G.adj_comm (C.phi (wOf u)) (wOf u)]
        exact heq.symm
      · have hxu_ge1 : C.phi (wOf u) ∈ C.A_ge1 := Finset.mem_image_of_mem C.phi hwuR
        have hxv_ge1 : C.phi (wOf v) ∈ C.A_ge1 := Finset.mem_image_of_mem C.phi hwvR
        have hwuF : wOf u ∈ C.fiber (C.phi (wOf u)) := C.mem_fiber_iff.mpr ⟨hwuR, rfl⟩
        have hwvF : wOf v ∈ C.fiber (C.phi (wOf v)) := C.mem_fiber_iff.mpr ⟨hwvR, rfl⟩
        have hk1 := C.killer_lemma_1 hxv_ge1 hxu_ge1 (Ne.symm hfeq) hwvF
        have hk2 := C.killer_lemma_1 hxu_ge1 hxv_ge1 hfeq hwuF
        rw [G.adj_comm (C.phi (wOf u)) (wOf v), G.adj_comm (C.phi (wOf v)) (wOf u)]
        exact hk1.trans ((G.adj_comm _ _).trans hk2.symm)
    have hwu_wv : G.Adj (wOf u) v ↔ G.Adj (wOf v) u :=
      h1.trans (h2.trans (hcross.trans (h4.symm.trans h3.symm)))
    exact (G.adj_comm v u).trans (hsep.trans (not_congr hwu_wv))
  -- Step 7: Apply Ore's Theorem to the non-isolated part `E₁₁` of `(E₁, Rel)`.
  let E11 : Finset V := E1.filter (fun u => ∃ v ∈ E1, Rel u v)
  let E12 : Finset V := E1 \ E11
  have hE11_sub : E11 ⊆ E1 := Finset.filter_subset _ _
  have hE11_noiso : ∀ u ∈ E11, ∃ v ∈ E11, Rel u v := by
    intro u hu
    obtain ⟨huE1, v, hvE1, huv⟩ := Finset.mem_filter.mp hu
    have hv_in_E11 : v ∈ E11 :=
      Finset.mem_filter.mpr ⟨hvE1, u, huE1, hRel_symm u huE1 v hvE1 huv⟩
    exact ⟨v, hv_in_E11, huv⟩
  obtain ⟨T1, hT1_sub, hT1_card, hT1_dom⟩ := exists_dominating_half
    (W := E11) (R := Rel)
    (fun u hu v hv => hRel_symm u (hE11_sub hu) v (hE11_sub hv))
    (fun u _ h => h.1 rfl)
    hE11_noiso
  -- Every `u ∈ E₁₂` has a separator in `E₂`!
  have hE12_sep_E2 : ∀ u ∈ E12, ∃ z ∈ E2, G.Adj u z ↔ ¬ G.Adj (wOf u) z := by
    intro u hu
    obtain ⟨huE1, hu_not_E11⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨z, hzEdd, hzu, hsep⟩ := hsep_in_Edd u huE1
    have hz_not_E1 : z ∉ E1 := fun hzE1 =>
      hu_not_E11 (Finset.mem_filter.mpr ⟨huE1, z, hzE1, hzu.symm, hsep⟩)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzEdd, hz_not_E1⟩, hsep⟩
  -- Step 8: Form `S_star = U' ∪ S_need ∪ E₂ ∪ T₁` and verify it is locating!
  let S_star : Finset V := ((U' ∪ S_need) ∪ E2) ∪ T1
  have hS_star_loc : IsLocating G S_star := by
    intro u hu v hv huv
    have hbase_sub : U' ∪ S_need ⊆ S_star :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hE2_sub : E2 ⊆ S_star := Finset.subset_union_right.trans Finset.subset_union_left
    have hT1_sub' : T1 ⊆ S_star := Finset.subset_union_right
    have hclass : ∀ t, t ∉ S_star → t ∈ A_rem ∪ C.R ∨ (t ∈ E1 ∧ t ∉ T1) := by
      intro t ht
      by_cases htS0 : t ∈ C.S0
      · by_cases htR : t ∈ C.R
        · exact Or.inl (Finset.mem_union_right _ htR)
        · have ht_ess : t ∈ C.S_ess := by
            by_contra hnot
            exact htR (Finset.mem_sdiff.mpr ⟨htS0, hnot⟩)
          have ht_not_Sneed : t ∉ S_need := fun h =>
            ht (hbase_sub (Finset.mem_union_right _ h))
          have ht_Edd : t ∈ Edd := Finset.mem_sdiff.mpr ⟨ht_ess, ht_not_Sneed⟩
          have ht_not_E2 : t ∉ E2 := fun h => ht (hE2_sub h)
          have ht_E1 : t ∈ E1 := by
            by_contra hnot
            exact ht_not_E2 (Finset.mem_sdiff.mpr ⟨ht_Edd, hnot⟩)
          exact Or.inr ⟨ht_E1, fun h => ht (hT1_sub' h)⟩
      · have htA : t ∈ C.A := (C.mem_A_iff t).mpr htS0
        have ht_not_U' : t ∉ U' := fun h => ht (hbase_sub (Finset.mem_union_left _ h))
        exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨htA, ht_not_U'⟩))
    have hU'Sneed_sub_AS : U' ∪ S_need ⊆ C.A ∪ S_need :=
      Finset.union_subset_union_left hU'_sub_A
    have hsep_E1_base : ∀ a ∈ E1, a ∉ T1 → ∀ b ∈ A_rem ∪ C.R,
        ∃ z ∈ S_star, G.Adj a z ↔ ¬ G.Adj b z := by
      intro a haE1 haT1 b hb
      by_cases hbw : b = wOf a
      · subst hbw
        by_cases haE11 : a ∈ E11
        · obtain ⟨t, htT1, _, hsep⟩ := hT1_dom a haE11 haT1
          exact ⟨t, hT1_sub' htT1, hsep⟩
        · have haE12 : a ∈ E12 := Finset.mem_sdiff.mpr ⟨haE1, haE11⟩
          obtain ⟨z, hzE2, hsep⟩ := hE12_sep_E2 a haE12
          exact ⟨z, hE2_sub hzE2, hsep⟩
      · obtain ⟨z, hz, hsep⟩ :=
          hbase_sep (wOf a) (Finset.mem_union_right _ (hwOf_mem a haE1)) b hb (Ne.symm hbw)
        have hag := hwOf_col a haE1 z (hU'Sneed_sub_AS hz)
        exact ⟨z, hbase_sub hz, hag.trans hsep⟩
    rcases hclass u hu with huB | ⟨huE1, huT1⟩
    · rcases hclass v hv with hvB | ⟨hvE1, hvT1⟩
      · obtain ⟨z, hz, hsep⟩ := hbase_sep u huB v hvB huv
        exact ⟨z, hbase_sub hz, hsep⟩
      · obtain ⟨z, hz, hsep⟩ := hsep_E1_base v hvE1 hvT1 u huB
        exact ⟨z, hz, by rw [iff_not_comm]; exact hsep⟩
    · rcases hclass v hv with hvB | ⟨hvE1, hvT1⟩
      · exact hsep_E1_base u huE1 huT1 v hvB
      · have hne_w : wOf u ≠ wOf v := hwOf_inj u huE1 v hvE1 huv
        obtain ⟨z, hz, hsep⟩ := hbase_sep (wOf u) (Finset.mem_union_right _ (hwOf_mem u huE1))
          (wOf v) (Finset.mem_union_right _ (hwOf_mem v hvE1)) hne_w
        have h1 := hwOf_col u huE1 z (hU'Sneed_sub_AS hz)
        have h2 := hwOf_col v hvE1 z (hU'Sneed_sub_AS hz)
        exact ⟨z, hbase_sub hz, h1.trans (hsep.trans (not_congr h2.symm))⟩
  -- Step 9: Cardinality comparison forces `E₁₁.card = 0` and `E₁₂.card = 0`, hence `E₁ = ∅`!
  have hS_star_card_le : S_star.card ≤ C.R.card + S_need.card + E2.card + T1.card := by
    have h1 : S_star.card ≤ ((U' ∪ S_need) ∪ E2).card + T1.card := Finset.card_union_le _ _
    have h2 := Finset.card_union_le (U' ∪ S_need) E2
    have h3 := Finset.card_union_le U' S_need
    omega
  have hS0_split : C.S0.card = C.R.card + S_need.card + E2.card + E11.card + E12.card := by
    have h1 := C.card_S_ess_add_R
    have h2 : Edd.card + S_need.card = C.S_ess.card :=
      Finset.card_sdiff_add_card_eq_card hS_need_sub
    have h3 : E2.card + E1.card = Edd.card :=
      Finset.card_sdiff_add_card_eq_card hE1_sub_Edd
    have h4 : E12.card + E11.card = E1.card :=
      Finset.card_sdiff_add_card_eq_card hE11_sub
    omega
  have hS0_le : C.S0.card ≤ S_star.card := C.hS0_min S_star hS_star_loc
  have hE1_empty : E1 = ∅ := by
    have hE11_zero : E11.card = 0 := by omega
    have hE12_zero : E12.card = 0 := by omega
    have h4 : E12.card + E11.card = E1.card := Finset.card_sdiff_add_card_eq_card hE11_sub
    exact Finset.card_eq_zero.mp (by omega)
  -- Step 10: Since `E₁ = ∅`, `A ∪ S_need` is a locating set of `G`!
  have hAS_loc : IsLocating G (C.A ∪ S_need) := by
    intro u hu v hv huv
    have hU'Sneed_sub_AS : U' ∪ S_need ⊆ C.A ∪ S_need :=
      Finset.union_subset_union_left hU'_sub_A
    have hclass : ∀ t, t ∉ C.A ∪ S_need → t ∈ C.R ∨ t ∈ Edd := by
      intro t ht
      have htS0 : t ∈ C.S0 := by
        by_contra hnot
        exact ht (Finset.mem_union_left _ ((C.mem_A_iff t).mpr hnot))
      by_cases htR : t ∈ C.R
      · exact Or.inl htR
      · have ht_ess : t ∈ C.S_ess := by
          by_contra hnot
          exact htR (Finset.mem_sdiff.mpr ⟨htS0, hnot⟩)
        exact Or.inr (Finset.mem_sdiff.mpr ⟨ht_ess, fun h => ht (Finset.mem_union_right _ h)⟩)
    have hsep_Edd_R : ∀ a ∈ Edd, ∀ w ∈ C.R, ∃ z ∈ C.A ∪ S_need, G.Adj a z ↔ ¬ G.Adj w z := by
      intro a haEdd w hwR
      by_contra hnone
      push Not at hnone
      have hcol : collides a w := fun z hz => by have := hnone z hz; tauto
      have haE1 : a ∈ E1 := Finset.mem_filter.mpr ⟨haEdd, w, hwR, hcol⟩
      rw [hE1_empty] at haE1
      exact Finset.notMem_empty a haE1
    rcases hclass u hu with huR | huE
    · rcases hclass v hv with hvR | hvE
      · obtain ⟨z, hz, hsep⟩ := hbase_sep u (Finset.mem_union_right _ huR)
          v (Finset.mem_union_right _ hvR) huv
        exact ⟨z, hU'Sneed_sub_AS hz, hsep⟩
      · obtain ⟨z, hz, hsep⟩ := hsep_Edd_R v hvE u huR
        exact ⟨z, hz, by rw [iff_not_comm]; exact hsep⟩
    · rcases hclass v hv with hvR | hvE
      · exact hsep_Edd_R u huE v hvR
      · obtain ⟨a, ha, hdiff⟩ :=
          C.hS_ess_min.ne_on_target (hEdd_sub_ess huE) (hEdd_sub_ess hvE) huv
        exact ⟨a, Finset.mem_union_left _ ha, hdiff⟩
  exact ⟨U', S_need, hU'_sub_A0, hU'_card, hU'_deg, hS_need_sub, hS_need_min, hAS_loc⟩

end MinLocCore

end MasterLemma

section MainTheorems

variable {V : Type*} [Fintype V]

/-- **Theorem A (Constructive Locating Bound)**:
Every twin-free graph `G` on `n ≥ 1` vertices has a locating set `S` with `5 * |S| ≤ 3 * n - 2`. -/
theorem exists_locating_five_mul_card_le
    (G : SimpleGraph V) (htf : IsTwinFree G) (hn : 1 ≤ Fintype.card V) :
    ∃ S : Finset V, IsLocating G S ∧ 5 * S.card ≤ 3 * Fintype.card V - 2 := by
  classical
  obtain ⟨S0, hS0_loc, _, hS0_min⟩ := exists_min_locating G
  have hS0_sep : Separates G S0 S0ᶜ := by
    intro u hu v hv huv
    exact hS0_loc u (Finset.mem_compl.mp hu) v (Finset.mem_compl.mp hv) huv
  obtain ⟨S_ess, hS_ess_sub, hS_ess_min⟩ := exists_minimal_separating G hS0_sep
  let C : MinLocCore G := ⟨S0, hS0_loc, hS0_min, S_ess, hS_ess_sub, hS_ess_min⟩
  have hCS0_eq : C.S0.card = S0.card := rfl
  -- `A = S₀ᶜ` is nonempty since `univ.erase v₀` is a locating set of card `n - 1`.
  have hA_ne : C.A.Nonempty := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hloc1 : IsLocating G (Finset.univ.erase v0) := by
      intro u hu v hv huv
      have hu' : u = v0 := by
        by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
      have hv' : v = v0 := by
        by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
      exact (huv (hu'.trans hv'.symm)).elim
    have hle := hS0_min (Finset.univ.erase v0) hloc1
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ] at hle
    have hsum := C.card_A_add_S0
    exact Finset.card_pos.mp (by omega)
  have hBondy_ess : C.S_ess.card + 1 ≤ C.A.card :=
    card_add_one_le_of_minimal_separating G C.hS_ess_min hA_ne
  have hsum_AS : C.A.card + C.S0.card = Fintype.card V := C.card_A_add_S0
  have hsum_eR : C.S_ess.card + C.R.card = C.S0.card := C.card_S_ess_add_R
  by_cases hR : C.R.Nonempty
  · obtain ⟨U', S_need, hU'_sub_A0, hU'_card, _, _, hS_need_min, hAS_loc⟩ :=
      C.exists_S_need_locating htf
    have hU'_sub_A : U' ⊆ C.A := hU'_sub_A0.trans C.A0_subset_A
    have hArem_ne : (C.A \ U').Nonempty := by
      obtain ⟨w, hwR⟩ := hR
      refine ⟨C.phi w, Finset.mem_sdiff.mpr ⟨C.phi_mem_A hwR, fun h => ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hU'_sub_A0 h)).2 (Finset.mem_image_of_mem C.phi hwR)
    have hBondy_need : S_need.card + 1 ≤ (C.A \ U').card :=
      card_add_one_le_of_minimal_separating G hS_need_min hArem_ne
    have hcard_Arem : (C.A \ U').card + U'.card = C.A.card :=
      Finset.card_sdiff_add_card_eq_card hU'_sub_A
    have hAS_le : C.S0.card ≤ (C.A ∪ S_need).card := C.hS0_min (C.A ∪ S_need) hAS_loc
    have hAS_card : (C.A ∪ S_need).card ≤ C.A.card + S_need.card := Finset.card_union_le _ _
    exact ⟨S0, hS0_loc, by omega⟩
  · have hR0 : C.R.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
    exact ⟨S0, hS0_loc, by omega⟩

/-- **Theorem A (Locating Number Bound)**:
For every twin-free graph `G` on `n ≥ 1` vertices, $5 L(G) \le 3n - 2$, i.e.,
$L(G) \le \lfloor (3n - 2) / 5 \rfloor$. -/
theorem five_mul_locatingNumber_le
    (G : SimpleGraph V) (htf : IsTwinFree G) (hn : 1 ≤ Fintype.card V) :
    5 * locatingNumber G ≤ 3 * Fintype.card V - 2 := by
  obtain ⟨S, hS, hcard⟩ := exists_locating_five_mul_card_le G htf hn
  have hle := locatingNumber_le_card G hS
  omega

/-- The auxiliary graph `G⁺` on `Option V` obtained by adjoining a single isolated vertex `none`. -/
def addIsolated {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

omit [Fintype V] in
lemma addIsolated_isTwinFree {G : SimpleGraph V} (htf : IsTwinFree G) (hnoiso : HasNoIsolated G) :
    IsTwinFree (addIsolated G) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some v =>
      obtain ⟨u, huv⟩ := hnoiso v
      refine ⟨some u, by simp, fun h => G.ne_of_adj huv (Option.some.inj h).symm, ?_⟩
      simp [addIsolated, huv]
  | some u =>
    cases b with
    | none =>
      obtain ⟨w, huw⟩ := hnoiso u
      refine ⟨some w, fun h => G.ne_of_adj huw (Option.some.inj h).symm, by simp, ?_⟩
      simp [addIsolated, huw]
    | some v =>
      have huv : u ≠ v := fun h => hab (congrArg some h)
      obtain ⟨z, hzu, hzv, hsep⟩ := htf u v huv
      exact ⟨some z, fun h => hzu (Option.some.inj h), fun h => hzv (Option.some.inj h), hsep⟩

/-- Any locating set of `G⁺` yields a locating-dominating set of `G` of no larger cardinality. -/
lemma locating_addIsolated_to_locDom {G : SimpleGraph V} {S' : Finset (Option V)}
    (hS' : IsLocating (addIsolated G) S') :
    ∃ T : Finset V, IsLocatingDominating G T ∧ T.card ≤ S'.card := by
  classical
  let T0 : Finset V := Finset.univ.filter (fun v => some v ∈ S')
  have hT0_mem : ∀ v : V, v ∈ T0 ↔ some v ∈ S' := fun v => by simp [T0]
  have hT0_loc : IsLocating G T0 := by
    intro u hu v hv huv
    have hu' : some u ∉ S' := fun h => hu ((hT0_mem u).mpr h)
    have hv' : some v ∉ S' := fun h => hv ((hT0_mem v).mpr h)
    obtain ⟨z, hzS', hsep⟩ := hS' (some u) hu' (some v) hv' (fun h => huv (Option.some.inj h))
    cases z with
    | none => simp [addIsolated] at hsep
    | some w => exact ⟨w, (hT0_mem w).mpr hzS', hsep⟩
  by_cases hnone : none ∈ S'
  · -- `none ∈ S'`, so `T0.card + 1 = S'.card`!
    have hcard_lt : T0.card + 1 = S'.card := by
      have himg : insert none (T0.image some) = S' := by
        ext a
        cases a with
        | none => simp [hnone]
        | some v => simp [T0]
      have hnot : none ∉ T0.image some := by simp
      rw [← himg, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Option.some_injective V)]
    by_cases hdom : IsDominating G T0
    · exact ⟨T0, ⟨hT0_loc, hdom⟩, by omega⟩
    · unfold IsDominating at hdom
      push Not at hdom
      obtain ⟨u0, hu0_not, hu0_noadj⟩ := hdom
      refine ⟨insert u0 T0, ⟨?_, ?_⟩, ?_⟩
      · intro u hu v hv huv
        have hu1 : u ∉ T0 := fun h => hu (Finset.mem_insert_of_mem h)
        have hv1 : v ∉ T0 := fun h => hv (Finset.mem_insert_of_mem h)
        obtain ⟨z, hz, hsep⟩ := hT0_loc u hu1 v hv1 huv
        exact ⟨z, Finset.mem_insert_of_mem hz, hsep⟩
      · intro u hu
        have hu1 : u ∉ T0 := fun h => hu (Finset.mem_insert_of_mem h)
        have hne : u ≠ u0 := fun h => hu (h ▸ Finset.mem_insert_self u0 T0)
        obtain ⟨z, hz, hsep⟩ := hT0_loc u hu1 u0 hu0_not hne
        have hzu0 : ¬ G.Adj u0 z := hu0_noadj z hz
        exact ⟨z, Finset.mem_insert_of_mem hz, by tauto⟩
      · rw [Finset.card_insert_of_notMem hu0_not]
        omega
  · -- `none ∉ S'`, so `T0` is already dominating and `T0.card = S'.card`!
    have hcard_eq : T0.card = S'.card := by
      have himg : T0.image some = S' := by
        ext a
        cases a with
        | none => simp [hnone]
        | some v => simp [T0]
      rw [← himg, Finset.card_image_of_injective _ (Option.some_injective V)]
    have hdom : IsDominating G T0 := by
      intro u hu
      have hu' : some u ∉ S' := fun h => hu ((hT0_mem u).mpr h)
      obtain ⟨z, hzS', hsep⟩ := hS' (some u) hu' none hnone (by simp)
      cases z with
      | none => simp [addIsolated] at hsep
      | some w =>
        simp only [addIsolated, not_false_eq_true, iff_true] at hsep
        exact ⟨w, (hT0_mem w).mpr hzS', hsep⟩
    exact ⟨T0, ⟨hT0_loc, hdom⟩, le_of_eq hcard_eq⟩

/-- **Theorem B (Constructive Locating-Dominating Bound)**:
Every twin-free graph `G` on `n` vertices without isolated vertices has a locating-dominating set
`S` with `5 * |S| ≤ 3 * n`, i.e., `|S| ≤ ⌊3n / 5⌋`. -/
theorem exists_locatingDominating_five_mul_card_le
    (G : SimpleGraph V) (htf : IsTwinFree G) (hnoiso : HasNoIsolated G) :
    ∃ S : Finset V, IsLocatingDominating G S ∧ 5 * S.card ≤ 3 * Fintype.card V := by
  classical
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨∅, ⟨?_, ?_⟩, by simp [hn0]⟩
    · intro u; exact (Fintype.card_eq_zero_iff.mp hn0).elim u
    · intro u; exact (Fintype.card_eq_zero_iff.mp hn0).elim u
  -- Work in `G⁺ = addIsolated G` on `Option V` of order `n + 1`.
  let Gp := addIsolated G
  have hGp_tf : IsTwinFree Gp := addIsolated_isTwinFree htf hnoiso
  obtain ⟨S0_G, hS0_G_ld, _, hS0_G_min⟩ := exists_min_locatingDominating G
  let S0 : Finset (Option V) := S0_G.image some
  have hS0_card : S0.card = S0_G.card :=
    Finset.card_image_of_injective _ (Option.some_injective V)
  have hnone_not_S0 : none ∉ S0 := by simp [S0]
  -- `S₀` is a locating set of `G⁺`.
  have hS0_loc : IsLocating Gp S0 := by
    intro a ha b hb hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some v =>
        have hv : v ∉ S0_G := fun h => hb (Finset.mem_image_of_mem some h)
        obtain ⟨z, hz, hadj⟩ := hS0_G_ld.2 v hv
        exact ⟨some z, Finset.mem_image_of_mem some hz, by simp [Gp, addIsolated, hadj]⟩
    | some u =>
      cases b with
      | none =>
        have hu : u ∉ S0_G := fun h => ha (Finset.mem_image_of_mem some h)
        obtain ⟨z, hz, hadj⟩ := hS0_G_ld.2 u hu
        exact ⟨some z, Finset.mem_image_of_mem some hz, by simp [Gp, addIsolated, hadj]⟩
      | some v =>
        have hu : u ∉ S0_G := fun h => ha (Finset.mem_image_of_mem some h)
        have hv : v ∉ S0_G := fun h => hb (Finset.mem_image_of_mem some h)
        obtain ⟨z, hz, hsep⟩ := hS0_G_ld.1 u hu v hv (fun h => hab (congrArg some h))
        exact ⟨some z, Finset.mem_image_of_mem some hz, hsep⟩
  -- `S₀` is a *minimum* locating set of `G⁺`!
  have hS0_min : ∀ S' : Finset (Option V), IsLocating Gp S' → S0.card ≤ S'.card := by
    intro S' hS'
    obtain ⟨T, hT_ld, hT_le⟩ := locating_addIsolated_to_locDom hS'
    have hmin := hS0_G_min T hT_ld
    omega
  have hS0_sep : Separates Gp S0 S0ᶜ := by
    intro u hu v hv huv
    exact hS0_loc u (Finset.mem_compl.mp hu) v (Finset.mem_compl.mp hv) huv
  obtain ⟨S_ess, hS_ess_sub, hS_ess_min⟩ := exists_minimal_separating Gp hS0_sep
  let C : MinLocCore Gp := ⟨S0, hS0_loc, hS0_min, S_ess, hS_ess_sub, hS_ess_min⟩
  have hCS0_eq : C.S0.card = S0.card := rfl
  have hnone_mem_A : none ∈ C.A := (C.mem_A_iff none).mpr hnone_not_S0
  have hA_ne : C.A.Nonempty := ⟨none, hnone_mem_A⟩
  have hBondy_ess : C.S_ess.card + 1 ≤ C.A.card :=
    card_add_one_le_of_minimal_separating Gp C.hS_ess_min hA_ne
  have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hsum_AS : C.A.card + C.S0.card = Fintype.card V + 1 := by
    have := C.card_A_add_S0; omega
  have hsum_eR : C.S_ess.card + C.R.card = C.S0.card := C.card_S_ess_add_R
  by_cases hR : C.R.Nonempty
  · obtain ⟨U', S_need, hU'_sub_A0, hU'_card, hU'_deg, hS_need_sub, hS_need_min, hAS_loc⟩ :=
      C.exists_S_need_locating hGp_tf
    have hU'_sub_A : U' ⊆ C.A := hU'_sub_A0.trans C.A0_subset_A
    -- `none` is isolated in `G⁺`, so `none ∉ U'`, hence `none ∈ A \ U'`.
    have hnone_not_U' : none ∉ U' := by
      intro h
      obtain ⟨w, hadj⟩ := hU'_deg none h
      exact hadj
    have hnone_mem_Arem : none ∈ C.A \ U' := Finset.mem_sdiff.mpr ⟨hnone_mem_A, hnone_not_U'⟩
    have hBondy_need : S_need.card + 1 ≤ (C.A \ U').card :=
      card_add_one_le_of_minimal_separating Gp hS_need_min ⟨none, hnone_mem_Arem⟩
    have hcard_Arem : (C.A \ U').card + U'.card = C.A.card :=
      Finset.card_sdiff_add_card_eq_card hU'_sub_A
    -- Delete `none` from `A ∪ S_need`: `S2_opt = (A.erase none) ∪ S_need` is STILL locating in `G⁺`!
    let S2_opt : Finset (Option V) := C.A.erase none ∪ S_need
    have hnone_not_Sneed : none ∉ S_need := fun h =>
      hnone_not_S0 (C.hS_ess_sub (hS_need_sub h))
    have hnone_not_S2 : none ∉ S2_opt := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · exact hnone_not_Sneed h2
    have hS2_loc : IsLocating Gp S2_opt := by
      intro a ha b hb hab
      -- Helper: any `x ∉ S2_opt` with `x ≠ none` has a neighbor in `S2_opt`!
      have hdom_S2 : ∀ x : Option V, x ∉ S2_opt → x ≠ none → ∃ z ∈ S2_opt, Gp.Adj x z := by
        intro x hx hx_ne
        have hx_not_A : x ∉ C.A := fun h =>
          hx (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx_ne, h⟩))
        have hxS0 : x ∈ C.S0 := by
          by_contra hnot
          exact hx_not_A ((C.mem_A_iff x).mpr hnot)
        by_cases hxR : x ∈ C.R
        · -- `x ∈ R`: either `φ(x) = none` (use `HasNoIsolated G`) or `φ(x) ≠ none` (use `S_need`)!
          by_cases hphi_none : C.phi x = none
          · -- `x` agrees with `none` on `S₀.erase x`, so `x` has no neighbor in `S₀`.
            cases x with
            | none => exact (hx_ne rfl).elim
            | some v =>
              obtain ⟨u, huv⟩ := hnoiso v
              have hu_not_S0 : some u ∉ C.S0 := by
                intro huS0
                have hne_uv : some u ≠ some v := fun h => G.ne_of_adj huv (Option.some.inj h).symm
                have hag := C.phi_agree hxR (Finset.mem_erase.mpr ⟨hne_uv, huS0⟩)
                rw [hphi_none] at hag
                exact hag.mp huv
              have huA : some u ∈ C.A := (C.mem_A_iff (some u)).mpr hu_not_S0
              exact ⟨some u, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, huA⟩), huv⟩
          · -- `φ(x) ∈ A_ge1 ⊆ A \ U'` and `φ(x) ≠ none`, so `S_need` separates `φ(x)` from `none`!
            have hphi_not_U' : C.phi x ∉ U' := fun h =>
              (Finset.mem_sdiff.mp (hU'_sub_A0 h)).2 (Finset.mem_image_of_mem C.phi hxR)
            have hphi_Arem : C.phi x ∈ C.A \ U' :=
              Finset.mem_sdiff.mpr ⟨C.phi_mem_A hxR, hphi_not_U'⟩
            obtain ⟨z, hz, hsep⟩ := hS_need_min.1 (C.phi x) hphi_Arem none hnone_mem_Arem hphi_none
            have hadj_phi : Gp.Adj (C.phi x) z := by
              have hno : ¬ Gp.Adj none z := id
              tauto
            have hadj_x : Gp.Adj x z := (C.phi_agree_S_ess hxR (hS_need_sub hz)).mpr hadj_phi
            exact ⟨z, Finset.mem_union_right _ hz, hadj_x⟩
        · -- `x ∈ S_ess`: by minimality of `S_ess`, `x` separates a pair in `A`, so has a neighbor in `A \ {none}`!
          have hx_ess : x ∈ C.S_ess := by
            by_contra hnot
            exact hxR (Finset.mem_sdiff.mpr ⟨hxS0, hnot⟩)
          obtain ⟨p, hpA, q, hqA, _, _, hsep⟩ := C.hS_ess_min.exists_private_pair hx_ess
          by_cases hpx : Gp.Adj p x
          · have hp_ne : p ≠ none := fun h => by subst h; exact hpx
            exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hp_ne, hpA⟩), hpx.symm⟩
          · have hqx : Gp.Adj q x := by tauto
            have hq_ne : q ≠ none := fun h => by subst h; exact hqx
            exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hq_ne, hqA⟩), hqx.symm⟩
      -- Now verify separation of `a ≠ b ∉ S2_opt`!
      by_cases ha_none : a = none
      · subst ha_none
        obtain ⟨z, hz, hadj⟩ := hdom_S2 b hb hab.symm
        have hno : ¬ Gp.Adj none z := id
        exact ⟨z, hz, ⟨fun h => (hno h).elim, fun h => (h hadj).elim⟩⟩
      · by_cases hb_none : b = none
        · subst hb_none
          obtain ⟨z, hz, hadj⟩ := hdom_S2 a ha hab
          have hno : ¬ Gp.Adj none z := id
          exact ⟨z, hz, ⟨fun _ => hno, fun _ => hadj⟩⟩
        · have ha_not_AS : a ∉ C.A ∪ S_need := fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact ha (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha_none, h1⟩))
            · exact ha (Finset.mem_union_right _ h2)
          have hb_not_AS : b ∉ C.A ∪ S_need := fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hb (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hb_none, h1⟩))
            · exact hb (Finset.mem_union_right _ h2)
          obtain ⟨z, hz, hsep⟩ := hAS_loc a ha_not_AS b hb_not_AS hab
          have hz_ne : z ≠ none := fun h => by
            subst h; simp [Gp, addIsolated] at hsep
          have hz_S2 : z ∈ S2_opt := by
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hz_ne, h1⟩)
            · exact Finset.mem_union_right _ h2
          exact ⟨z, hz_S2, hsep⟩
    have hS2_le : C.S0.card ≤ S2_opt.card := C.hS0_min S2_opt hS2_loc
    have hS2_card : S2_opt.card ≤ (C.A.card - 1) + S_need.card := by
      have h1 := Finset.card_union_le (C.A.erase none) S_need
      rw [Finset.card_erase_of_mem hnone_mem_A] at h1
      exact h1
    exact ⟨S0_G, hS0_G_ld, by omega⟩
  · have hR0 : C.R.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
    exact ⟨S0_G, hS0_G_ld, by omega⟩

/-- **Theorem B (World-Record Locating-Domination Bound)**:
For every finite twin-free graph `G` without isolated vertices,
$$5 \gamma_L(G) \le 3n, \qquad\text{i.e.,}\qquad \gamma_L(G) \le \left\lfloor \frac{3n}{5} \right\rfloor.$$ -/
theorem five_mul_locatingDominationNumber_le
    (G : SimpleGraph V) (htf : IsTwinFree G) (hnoiso : HasNoIsolated G) :
    5 * locatingDominationNumber G ≤ 3 * Fintype.card V := by
  obtain ⟨S, hS, hcard⟩ := exists_locatingDominating_five_mul_card_le G htf hnoiso
  have hle := locatingDominationNumber_le_card G hS
  omega

/-- Equivalent floor form of Theorem B: $\gamma_L(G) \le \lfloor 3n / 5 \rfloor$. -/
theorem locatingDominationNumber_le_three_fifths
    (G : SimpleGraph V) (htf : IsTwinFree G) (hnoiso : HasNoIsolated G) :
    locatingDominationNumber G ≤ 3 * Fintype.card V / 5 := by
  have h := five_mul_locatingDominationNumber_le G htf hnoiso
  omega

/-- **Theorem C (All Twin-Free Graphs, Including Graphs with an Isolated Vertex)**:
Every finite twin-free graph `G` on `n` vertices satisfies `5 * γ_L(G) ≤ 3 * n + 2`, i.e.,
$\gamma_L(G) \le \lfloor (3n + 2) / 5 \rfloor$. -/
theorem five_mul_locatingDominationNumber_le_all_twinFree
    (G : SimpleGraph V) (htf : IsTwinFree G) :
    5 * locatingDominationNumber G ≤ 3 * Fintype.card V + 2 := by
  classical
  by_cases hnoiso : HasNoIsolated G
  · have h := five_mul_locatingDominationNumber_le G htf hnoiso
    omega
  · unfold HasNoIsolated at hnoiso
    push Not at hnoiso
    obtain ⟨v0, hv0⟩ := hnoiso
    -- Restrict `G` to `V' = {v : V // v ≠ v0}`: it is twin-free AND isolate-free!
    let V' := {v : V // v ≠ v0}
    let G' : SimpleGraph V' :=
      { Adj := fun a b => G.Adj a.1 b.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => G.loopless.irrefl a.1 h⟩ }
    have hG'_tf : IsTwinFree G' := by
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      obtain ⟨z, hza, hzb, hsep⟩ := htf a.1 b.1 hne
      have hzv0 : z ≠ v0 := by
        intro h; subst h
        have h1 : ¬ G.Adj a.1 z := fun hadj => hv0 a.1 hadj.symm
        have h2 : ¬ G.Adj b.1 z := fun hadj => hv0 b.1 hadj.symm
        tauto
      exact ⟨⟨z, hzv0⟩, fun h => hza (congrArg Subtype.val h),
        fun h => hzb (congrArg Subtype.val h), hsep⟩
    have hG'_noiso : HasNoIsolated G' := by
      intro a
      by_contra hnone
      push Not at hnone
      -- Then `a.1` has no neighbors in `G` either, making `a.1` and `v0` false twins!
      obtain ⟨z, hza, hzv0, hsep⟩ := htf a.1 v0 a.2
      have h1 : ¬ G.Adj v0 z := hv0 z
      have h2 : ¬ G.Adj a.1 z := hnone ⟨z, hzv0⟩
      tauto
    obtain ⟨S', hS'_ld, hS'_card⟩ := exists_locatingDominating_five_mul_card_le G' hG'_tf hG'_noiso
    let S : Finset V := insert v0 (S'.image Subtype.val)
    have hv0_not : v0 ∉ S'.image Subtype.val := by
      intro h
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      exact a.2 ha
    have hS_ld : IsLocatingDominating G S := by
      constructor
      · intro u hu v hv huv
        have hu0 : u ≠ v0 := fun h => hu (h ▸ Finset.mem_insert_self v0 _)
        have hv0' : v ≠ v0 := fun h => hv (h ▸ Finset.mem_insert_self v0 _)
        have hu' : ⟨u, hu0⟩ ∉ S' := fun h => hu (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        have hv' : ⟨v, hv0'⟩ ∉ S' := fun h => hv (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        obtain ⟨z, hzS', hsep⟩ := hS'_ld.1 ⟨u, hu0⟩ hu' ⟨v, hv0'⟩ hv' (fun h => huv (congrArg Subtype.val h))
        exact ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzS'), hsep⟩
      · intro u hu
        have hu0 : u ≠ v0 := fun h => hu (h ▸ Finset.mem_insert_self v0 _)
        have hu' : ⟨u, hu0⟩ ∉ S' := fun h => hu (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        obtain ⟨z, hzS', hadj⟩ := hS'_ld.2 ⟨u, hu0⟩ hu'
        exact ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzS'), hadj⟩
    have hS_card : S.card = S'.card + 1 := by
      rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ Subtype.val_injective]
    have hV'_card : Fintype.card V' + 1 = Fintype.card V := by
      have h := Fintype.card_subtype_compl (fun v : V => v = v0)
      simp only [Fintype.card_unique] at h
      have hv0_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
      change Fintype.card {v : V // ¬ v = v0} + 1 = Fintype.card V
      omega
    have hle := locatingDominationNumber_le_card G hS_ld
    omega

end MainTheorems

end TwinFreeLocationDomination
