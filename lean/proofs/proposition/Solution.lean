import Mathlib
import Target

theorem Wheel.cycle_two_nbrs {V : Type} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) {v : V} (hv : v ∈ p.support) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ p.support ∧ b ∈ p.support := by
  have h := hp.ncard_neighborSet_toSubgraph_eq_two hv
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp h
  have ha : p.toSubgraph.Adj v a := by
    have : a ∈ p.toSubgraph.neighborSet v := by rw [hs]; simp
    exact this
  have hb : p.toSubgraph.Adj v b := by
    have : b ∈ p.toSubgraph.neighborSet v := by rw [hs]; simp
    exact this
  exact ⟨a, b, hab, ha.adj_sub, hb.adj_sub,
    p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert ha.symm),
    p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hb.symm)⟩

theorem Wheel.tri_not_acyclic {V : Type} {H : SimpleGraph V} {a b c : V}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : ¬ H.IsAcyclic := by
  classical
  intro h
  exact h.cliqueFree_three {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

theorem Wheel.rim_step {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    {u : Option (Fin (m + 3))} (p : G.Walk u u) (hp : p.IsCycle) (hnone : none ∉ p.support)
    (i : Fin (m + 3)) (hi : some i ∈ p.support) : some (i + 1) ∈ p.support := by
  obtain ⟨a, b, hab, ha, hb, has, hbs⟩ := Wheel.cycle_two_nbrs p hp hi
  cases a with
  | none => exact absurd has hnone
  | some a =>
    cases b with
    | none => exact absurd hbs hnone
    | some b =>
      rw [hrim, SimpleGraph.cycleGraph_adj] at ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact absurd (congrArg some (sub_right_injective (ha.trans hb.symm))) hab
        · have : b = i + 1 := by rw [← hb]; abel
          rw [← this]; exact hbs
      · have : a = i + 1 := by rw [← ha]; abel
        rw [← this]; exact has

open Fin.NatCast Fin.CommRing in
theorem Wheel.rim_full {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    {u : Option (Fin (m + 3))} (p : G.Walk u u) (hp : p.IsCycle) (hnone : none ∉ p.support)
    (j : Fin (m + 3)) : some j ∈ p.support := by
  have hu : u ∈ p.support := p.start_mem_support
  cases u with
  | none => exact absurd hu hnone
  | some i0 =>
    have key : ∀ k : ℕ, some (i0 + (k : Fin (m + 3))) ∈ p.support := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := Wheel.rim_step G hrim p hp hnone _ ih
        have e : i0 + ((k + 1 : ℕ) : Fin (m + 3)) = i0 + (k : Fin (m + 3)) + 1 := by
          rw [Nat.cast_succ, add_assoc]
        rw [e]; exact this
    have := key (j - i0).val
    rw [Fin.cast_val_eq_self] at this
    have e : i0 + (j - i0) = j := by abel
    rw [e] at this; exact this

theorem Wheel.two_disjoint {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    {u v : Option (Fin (m + 3))} (p : G.Walk u u) (q : G.Walk v v) (hp : p.IsCycle)
    (hq : q.IsCycle) (hnone : none ∉ p.support)
    (hdisj : ∀ x, x ∈ p.support → x ∉ q.support) : False := by
  have hfull := Wheel.rim_full G hrim p hp hnone
  have hv : v ∈ q.support := q.start_mem_support
  cases v with
  | some j => exact hdisj _ (hfull j) hv
  | none =>
    obtain ⟨a, b, -, ha, -, has, -⟩ := Wheel.cycle_two_nbrs q hq hv
    cases a with
    | none => exact G.irrefl ha
    | some a => exact hdisj _ (hfull a) has

theorem Wheel.packing_le_one {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    (k : ℕ) (hk : HasCyclePacking G k) : k ≤ 1 := by
  by_contra hlt
  obtain ⟨c, hc, hd⟩ := hk
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  have hne : (⟨0, h0⟩ : Fin k) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  by_cases hn : none ∈ (c ⟨0, h0⟩).2.support
  · exact Wheel.two_disjoint G hrim (c ⟨1, h1⟩).2 (c ⟨0, h0⟩).2 (hc _) (hc _)
      (hd _ _ hne _ hn) (hd _ _ hne.symm)
  · exact Wheel.two_disjoint G hrim (c ⟨0, h0⟩).2 (c ⟨1, h1⟩).2 (hc _) (hc _)
      hn (hd _ _ hne)

theorem Wheel.two_ne_zero (m : ℕ) : (1 : Fin (m + 3)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem Wheel.adj_succ {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    (j : Fin (m + 3)) : G.Adj (some j) (some (j + 1)) := by
  rw [hrim, SimpleGraph.cycleGraph_adj]
  right; abel

theorem Wheel.packing_one {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hhub : ∀ i, G.Adj none (some i))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j) :
    HasCyclePacking G 1 := by
  have hna : ¬ G.IsAcyclic :=
    Wheel.tri_not_acyclic (hhub 0) (hhub (0 + 1)) (Wheel.adj_succ G hrim 0)
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hna
  obtain ⟨v, p, hp⟩ := hna
  refine ⟨fun _ => ⟨v, p⟩, fun _ => hp, ?_⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

theorem Wheel.packing_eq {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hhub : ∀ i, G.Adj none (some i))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j) :
    cyclePackingNumber G = 1 := by
  unfold cyclePackingNumber
  exact IsGreatest.csSup_eq ⟨Wheel.packing_one G hhub hrim,
    fun k hk => Wheel.packing_le_one G hrim k hk⟩

theorem Wheel.succ_val_gt {m : ℕ} (i a : Fin (m + 3)) (h : a = i + 1) (ha0 : a ≠ 0) :
    i.val < a.val := by
  subst h
  rw [Fin.val_add, Fin.val_one]
  rcases Nat.lt_or_ge (i.val + 1) (m + 3) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · exfalso
    apply ha0
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    have : i.val + 1 = m + 3 := by omega
    rw [this]; simp

theorem Wheel.path_acyclic {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j) :
    (G.induce (((({none, some 0} : Finset (Option (Fin (m + 3)))) :
      Set (Option (Fin (m + 3)))))ᶜ)).IsAcyclic := by
  classical
  intro v c hc
  let f : {x // x ∈ ((({none, some 0} : Finset (Option (Fin (m + 3)))) :
      Set (Option (Fin (m + 3)))))ᶜ} → ℕ := fun x => x.1.elim 0 Fin.val
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image f
    ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  obtain ⟨a, b, hab, ha, hb, has, hbs⟩ := Wheel.cycle_two_nbrs c hc hw
  have hfa := hmax a (by simpa using has)
  have hfb := hmax b (by simpa using hbs)
  have ha' : G.Adj w.1 a.1 := ha
  have hb' : G.Adj w.1 b.1 := hb
  obtain ⟨w, hwm⟩ := w
  obtain ⟨a, ham⟩ := a
  obtain ⟨b, hbm⟩ := b
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hwm ham hbm
  cases w with
  | none => exact hwm.1 rfl
  | some i =>
    cases a with
    | none => exact ham.1 rfl
    | some a =>
      cases b with
      | none => exact hbm.1 rfl
      | some b =>
        have ha0 : a ≠ 0 := fun h => ham.2 (congrArg some h)
        have hb0 : b ≠ 0 := fun h => hbm.2 (congrArg some h)
        simp only [f, Option.elim] at hfa hfb
        rw [hrim, SimpleGraph.cycleGraph_adj] at ha' hb'
        have hA : i - a = 1 := by
          rcases ha' with h | h
          · exact h
          · have := Wheel.succ_val_gt i a (by rw [← h]; abel) ha0
            omega
        have hB : i - b = 1 := by
          rcases hb' with h | h
          · exact h
          · have := Wheel.succ_val_gt i b (by rw [← h]; abel) hb0
            omega
        apply hab
        apply Subtype.ext
        exact congrArg some (sub_right_injective (hA.trans hB.symm))

theorem Wheel.rim_not_acyclic {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    (s : Set (Option (Fin (m + 3)))) (hs : ∀ i, some i ∈ s) : ¬ (G.induce s).IsAcyclic := by
  intro h
  let f : SimpleGraph.cycleGraph (m + 3) →g G.induce s :=
    ⟨fun i => ⟨some i, hs i⟩, fun {a b} hab => (hrim a b).mpr hab⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Option.some.inj this
  exact (h.comap f hinj) _ SimpleGraph.cycleGraph.isCycle_cycle

theorem Wheel.fvs_ge {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hhub : ∀ i, G.Adj none (some i))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j)
    (X : Finset (Option (Fin (m + 3))))
    (hX : (G.induce ((X : Set (Option (Fin (m + 3))))ᶜ)).IsAcyclic) : 2 ≤ X.card := by
  by_contra hlt
  have hcard : X.card ≤ 1 := by omega
  have huniq : ∀ a b, a ∈ X → b ∈ X → a = b :=
    fun a b ha hb => Finset.card_le_one_iff.mp hcard ha hb
  by_cases hn : none ∈ X
  · refine Wheel.rim_not_acyclic G hrim _ (fun i => ?_) hX
    intro hi
    exact Option.some_ne_none i (huniq _ _ hi hn)
  · have hex : ∃ j : Fin (m + 3), some j ∉ X ∧ some (j + 1) ∉ X := by
      by_cases he : ∃ i, some i ∈ X
      · obtain ⟨i, hi⟩ := he
        refine ⟨i + 1, fun h => ?_, fun h => ?_⟩
        · have := Option.some.inj (huniq _ _ h hi)
          simp at this
        · have := Option.some.inj (huniq _ _ h hi)
          rw [add_assoc] at this
          exact Wheel.two_ne_zero m (by simpa using this)
      · exact ⟨0, fun h => he ⟨_, h⟩, fun h => he ⟨_, h⟩⟩
    obtain ⟨j, hj1, hj2⟩ := hex
    have hn' : (none : Option (Fin (m + 3))) ∈ ((X : Set (Option (Fin (m + 3))))ᶜ) := by simpa using hn
    have h1' : some j ∈ ((X : Set (Option (Fin (m + 3))))ᶜ) := by simpa using hj1
    have h2' : some (j + 1) ∈ ((X : Set (Option (Fin (m + 3))))ᶜ) := by simpa using hj2
    refine Wheel.tri_not_acyclic (H := G.induce ((X : Set (Option (Fin (m + 3))))ᶜ))
      (a := ⟨none, hn'⟩) (b := ⟨some j, h1'⟩) (c := ⟨some (j + 1), h2'⟩) ?_ ?_ ?_ hX
    · exact hhub j
    · exact hhub (j + 1)
    · exact Wheel.adj_succ G hrim j

theorem Wheel.fvs_eq {m : ℕ} (G : SimpleGraph (Option (Fin (m + 3))))
    (hhub : ∀ i, G.Adj none (some i))
    (hrim : ∀ i j, G.Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j) :
    feedbackVertexNumber G = 2 := by
  unfold feedbackVertexNumber
  refine IsLeast.csInf_eq ⟨⟨{none, some 0}, ?_, Wheel.path_acyclic G hrim⟩, ?_⟩
  · rw [Finset.card_pair]; simp
  · rintro k ⟨X, rfl, hX⟩
    exact Wheel.fvs_ge G hhub hrim X hX

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn G hhub hrim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨Wheel.packing_eq G hhub hrim, Wheel.fvs_eq G hhub hrim⟩
