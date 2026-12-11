import Mathlib

def wishpool_target_prop : Prop :=
  let family (cycleLength extraCenter : ℕ) (center : Fin (cycleLength + extraCenter))
      (allowedChildCount : ℕ → Prop) (supports : Set (Fin (cycleLength + extraCenter))) : Prop :=
    ∀ (k : ℕ) (directLeaves : Fin (cycleLength + extraCenter) → ℕ) (childLeaves : Fin k → ℕ),
      allowedChildCount k →
      (∀ i, 0 < directLeaves i ↔ i ∈ supports) →
      (∀ j, 0 < childLeaves j) →
      let Core := Fin (cycleLength + extraCenter)
      let DirectLeaf := Σ i : Core, Fin (directLeaves i)
      let ChildLeaf := Σ j : Fin k, Fin (childLeaves j)
      let Vertex := Core ⊕ (Fin k ⊕ (DirectLeaf ⊕ ChildLeaf))
      let root : Vertex := Sum.inl center
      let orientedEdge (x y : Vertex) : Prop :=
        match x, y with
        | Sum.inl i, Sum.inl j =>
            (i.val < cycleLength ∧ j.val < cycleLength ∧
              (j.val = i.val + 1 ∨ (i.val + 1 = cycleLength ∧ j.val = 0))) ∨
            (cycleLength ≤ i.val ∧ j.val = 0)
        | Sum.inl i, Sum.inr (Sum.inl _) => i = center
        | Sum.inl i, Sum.inr (Sum.inr (Sum.inl leaf)) => i = leaf.1
        | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr leaf)) => j = leaf.1
        | _, _ => False
      let G : SimpleGraph Vertex :=
        { Adj := fun x y => x ≠ y ∧ (orientedEdge x y ∨ orientedEdge y x)
          symm := ⟨by
            intro x y h
            exact ⟨Ne.symm h.1, h.2.elim Or.inr Or.inl⟩⟩
          loopless := ⟨by
            intro x h
            exact h.1 rfl⟩ }
      let dominates (H : SimpleGraph Vertex) (S : Set Vertex) : Prop :=
        ∀ v, v ∈ S ∨ ∃ w ∈ S, H.Adj v w
      let globallyDominates (S : Set Vertex) : Prop :=
        dominates G S ∧ dominates Gᶜ S
      let isGCPartition (blocks : Set (Set Vertex)) : Prop :=
        Setoid.IsPartition blocks ∧
          ∀ A ∈ blocks, ∃ B ∈ blocks,
            B ≠ A ∧ Disjoint A B ∧ ¬ globallyDominates A ∧
              ¬ globallyDominates B ∧ globallyDominates (A ∪ B)
      let blockCount (blocks : Set (Set Vertex)) : ℕ :=
        Nat.card {A : Set Vertex // A ∈ blocks}
      let bound := Nat.card Vertex - Nat.card {v : Vertex // G.Adj root v} + 1
      (∃ blocks, isGCPartition blocks ∧ blockCount blocks = bound) ∧
        (∀ blocks, isGCPartition blocks → blockCount blocks ≤ bound)
  -- Figure 3. The cycle vertices are a, b, c, d, e in order.
  family 5 0 0 (fun k => 1 ≤ k) ∅ ∧
  family 5 0 0 (fun k => 1 ≤ k) {0} ∧
  family 5 0 0 (fun k => 1 ≤ k) {4} ∧
  family 5 0 0 (fun k => 1 ≤ k) {0, 4} ∧
  family 5 0 0 (fun k => 1 ≤ k) {1, 4} ∧
  family 5 0 0 (fun k => 1 ≤ k) {0, 1, 4} ∧
  -- Figure 4. The cycle vertices are a, b, c, d in order.
  family 4 0 0 (fun k => k = 0) {0, 1, 3} ∧
  family 4 0 0 (fun k => 1 ≤ k) {3} ∧
  family 4 0 0 (fun k => 1 ≤ k) {0, 3} ∧
  family 4 0 0 (fun k => 1 ≤ k) {1, 3} ∧
  family 4 0 0 (fun k => 1 ≤ k) {0, 1, 3} ∧
  -- Figure 5. The cycle vertices are a, b, c in order.
  family 3 0 0 (fun k => 1 ≤ k) {0, 2} ∧
  family 3 0 0 (fun k => 1 ≤ k) {1, 2} ∧
  family 3 0 0 (fun k => 1 ≤ k) {0, 1, 2} ∧
  -- Figure 5. Vertex a is off the triangle and attaches to vertex t at index zero.
  family 3 1 3 (fun k => k = 1) {3} ∧
  family 3 1 3 (fun k => 2 ≤ k) ∅ ∧
  family 3 1 3 (fun k => 2 ≤ k) {3} ∧
  family 3 1 3 (fun k => k = 1) {0, 3} ∧
  family 3 1 3 (fun k => 2 ≤ k) {0} ∧
  family 3 1 3 (fun k => 2 ≤ k) {0, 3}
