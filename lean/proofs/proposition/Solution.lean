import Target

private def dom {V : Type*} (H : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, H.Adj v w

private def gdom {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  dom G S ∧ dom Gᶜ S

private def isGCP {V : Type*} (G : SimpleGraph V) (blocks : Set (Set V)) : Prop :=
  Setoid.IsPartition blocks ∧
    ∀ A ∈ blocks, ∃ B ∈ blocks,
      B ≠ A ∧ Disjoint A B ∧ ¬ gdom G A ∧ ¬ gdom G B ∧ gdom G (A ∪ B)

private noncomputable def bCount {V : Type*} (blocks : Set (Set V)) : ℕ :=
  Nat.card {A : Set V // A ∈ blocks}

private lemma gc_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (hN_ne : ∃ x : V, G.Adj a x)
    (hN_dom : dom G {x : V | G.Adj a x})
    (h_no_univ : ∀ v : V, ∃ u : V, u ≠ v ∧ ¬ G.Adj u v)
    (h_no_common : ∀ u : V, u ≠ a → ∃ x : V, G.Adj a x ∧ ¬ G.Adj u x) :
    ∃ blocks : Set (Set V), isGCP G blocks ∧
      bCount blocks = Nat.card V - Nat.card {v : V // G.Adj a v} + 1 := by
  classical
  let N : Set V := {x : V | G.Adj a x}
  let blocks : Set (Set V) := insert N (Set.image (fun v : V => ({v} : Set V)) Nᶜ)
  have hN_nonempty : N.Nonempty := hN_ne
  have hN_not_gdom : ¬ gdom G N := by
    intro ⟨_, hcomp⟩
    rcases hcomp a with ha | ⟨w, hw, hadj⟩
    · exact G.loopless.irrefl a ha
    · exact hadj.2 hw
  have hsing_not_gdom : ∀ v : V, ¬ gdom G ({v} : Set V) := by
    intro v ⟨hdom, _⟩
    rcases h_no_univ v with ⟨u, huv, hnadj⟩
    rcases hdom u with hu | ⟨w, hw, hadj⟩
    · exact huv (Set.mem_singleton_iff.mp hu)
    · rw [Set.mem_singleton_iff.mp hw] at hadj
      exact hnadj hadj
  have hpair_gdom : ∀ v : V, v ∉ N → gdom G (N ∪ {v}) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · intro u
      rcases hN_dom u with hu | ⟨w, hw, hadj⟩
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨w, Or.inl hw, hadj⟩
    · intro u
      by_cases hua : u = a
      · subst hua
        by_cases hva : v = u
        · subst hva
          exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨v, Or.inr rfl, ⟨Ne.symm hva, hv⟩⟩
      · rcases h_no_common u hua with ⟨x, hax, hnux⟩
        by_cases hux : u = x
        · subst hux
          exact Or.inl (Or.inl hax)
        · exact Or.inr ⟨x, Or.inl hax, ⟨hux, hnux⟩⟩
  have hN_ne_sing : ∀ v : V, v ∉ N → N ≠ ({v} : Set V) := by
    intro v hv heq
    have : v ∈ N := by rw [heq]; exact Set.mem_singleton v
    exact hv this
  have hpart : Setoid.IsPartition blocks := by
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases hmem with h1 | ⟨v, _, h2⟩
      · rcases hN_nonempty with ⟨x, hx⟩
        rw [← h1] at hx
        exact hx
      · have : v ∈ (∅ : Set V) := by rw [← h2]; exact Set.mem_singleton v
        exact this
    · intro v
      by_cases hv : v ∈ N
      · refine ⟨N, ⟨Set.mem_insert _ _, hv⟩, ?_⟩
        rintro B ⟨hB, hvB⟩
        rcases hB with rfl | ⟨w, hw, rfl⟩
        · rfl
        · exfalso
          rw [Set.mem_singleton_iff.mp hvB] at hv
          exact hw hv
      · refine ⟨{v}, ⟨Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩, Set.mem_singleton v⟩, ?_⟩
        rintro B ⟨hB, hvB⟩
        rcases hB with rfl | ⟨w, _, rfl⟩
        · exact (hv hvB).elim
        · rw [Set.mem_singleton_iff.mp hvB]
  have ha_not_N : a ∉ N := G.loopless.irrefl a
  have hgcp : isGCP G blocks := by
    refine ⟨hpart, ?_⟩
    intro A hA
    rcases hA with rfl | ⟨v, hv, rfl⟩
    · refine ⟨{a}, Set.mem_insert_of_mem _ ⟨a, ha_not_N, rfl⟩, ?_, ?_, hN_not_gdom, hsing_not_gdom a, hpair_gdom a ha_not_N⟩
      · exact (hN_ne_sing a ha_not_N).symm
      · rw [Set.disjoint_singleton_right]; exact ha_not_N
    · refine ⟨N, Set.mem_insert _ _, hN_ne_sing v hv, ?_, hsing_not_gdom v, hN_not_gdom, ?_⟩
      · rw [Set.disjoint_singleton_left]; exact hv
      · rw [Set.union_comm]; exact hpair_gdom v hv
  refine ⟨blocks, hgcp, ?_⟩
  have hcard_blocks : bCount blocks = Nat.card {v : V // v ∉ N} + 1 := by
    unfold bCount
    let f : Option {v : V // v ∉ N} → {A : Set V // A ∈ blocks} := fun x =>
      match x with
      | none => ⟨N, Set.mem_insert _ _⟩
      | some v => ⟨{v.1}, Set.mem_insert_of_mem _ ⟨v.1, v.2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some v =>
            have : N = {v.1} := congrArg Subtype.val hxy
            exact (hN_ne_sing v.1 v.2 this).elim
        | some u =>
          cases y with
          | none =>
            have : ({u.1} : Set V) = N := congrArg Subtype.val hxy
            exact (hN_ne_sing u.1 u.2 this.symm).elim
          | some v =>
            have : ({u.1} : Set V) = {v.1} := congrArg Subtype.val hxy
            exact congrArg some (Subtype.ext (Set.singleton_eq_singleton_iff.mp this))
      · rintro ⟨A, hA⟩
        rcases hA with rfl | ⟨v, hv, rfl⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some ⟨v, hv⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  rw [hcard_blocks]
  have hsplit : Nat.card {v : V // v ∉ N} + Nat.card {v : V // G.Adj a v} = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card {v : V // v ∉ N} = Fintype.card {v : V // ¬ G.Adj a v} := rfl
    have hle : Fintype.card {v : V // G.Adj a v} ≤ Fintype.card V :=
      Fintype.card_subtype_le (fun v : V => G.Adj a v)
    rw [h1, Fintype.card_subtype_compl]
    omega
  omega

private lemma partition_finset_sum {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Set (Set V)) (hpart : Setoid.IsPartition blocks) :
    ∃ (P : Finset (Finset V)),
      (∀ X ∈ P, X.Nonempty) ∧
      (∀ X ∈ P, (X : Set V) ∈ blocks) ∧
      (∀ S ∈ blocks, ∃ X ∈ P, (X : Set V) = S) ∧
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) ∧
      P.card = bCount blocks ∧
      P.sum Finset.card = Fintype.card V := by
  classical
  let P : Finset (Finset V) := Finset.univ.filter (fun X : Finset V => (X : Set V) ∈ blocks)
  have hP_ne : ∀ X ∈ P, X.Nonempty := by
    intro X hX
    have hmem : (X : Set V) ∈ blocks := (Finset.mem_filter.mp hX).2
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hpart.1 (by simpa using hmem)
  have hP_mem : ∀ X ∈ P, (X : Set V) ∈ blocks := fun X hX => (Finset.mem_filter.mp hX).2
  have hP_surj : ∀ S ∈ blocks, ∃ X ∈ P, (X : Set V) = S := by
    intro S hS
    refine ⟨S.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS⟩, by simp⟩
  have hP_disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hne
    rw [Finset.disjoint_left]
    intro v hvX hvY
    rcases hpart.2 v with ⟨B, _, huniq⟩
    have hXB : (X : Set V) = B := huniq (X : Set V) ⟨hP_mem X hX, hvX⟩
    have hYB : (Y : Set V) = B := huniq (Y : Set V) ⟨hP_mem Y hY, hvY⟩
    exact hne (Finset.coe_injective (hXB.trans hYB.symm))
  have hP_card : P.card = bCount blocks := by
    unfold bCount
    let f : {X : Finset V // X ∈ P} → {A : Set V // A ∈ blocks} :=
      fun X => ⟨(X.1 : Set V), hP_mem X.1 X.2⟩
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro X Y hXY
        exact Subtype.ext (Finset.coe_injective (congrArg Subtype.val hXY))
      · rintro ⟨S, hS⟩
        rcases hP_surj S hS with ⟨X, hX, hXS⟩
        exact ⟨⟨X, hX⟩, Subtype.ext hXS⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hP_sum : P.sum Finset.card = Fintype.card V := by
    have hunion : P.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      rcases hpart.2 v with ⟨S, ⟨hS, hvS⟩, _⟩
      rcases hP_surj S hS with ⟨X, hX, hXS⟩
      exact ⟨X, hX, by rw [← Finset.mem_coe, hXS]; exact hvS⟩
    rw [← Finset.card_univ, ← hunion, Finset.card_biUnion]
    · rfl
    · intro X hX Y hY hne
      exact hP_disj X hX Y hY hne
  exact ⟨P, hP_ne, hP_mem, hP_surj, hP_disj, hP_card, hP_sum⟩

private lemma deficit_sum {V : Type*} [DecidableEq V]
    (P : Finset (Finset V)) (hne : ∀ X ∈ P, X.Nonempty) :
    P.sum (fun X => X.card - 1) + P.card = P.sum Finset.card := by
  have h1 : P.sum (fun X => X.card - 1) + P.sum (fun _ => 1) = P.sum Finset.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X hX => ?_
    have := (hne X hX).card_pos
    omega
  simpa using h1

private lemma two_blocks_card_le {V : Type*} [DecidableEq V]
    (P : Finset (Finset V))
    (X Y : Finset V) (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y) :
    (X.card - 1) + (Y.card - 1) ≤ P.sum (fun Z => Z.card - 1) := by
  have hsub : ({X, Y} : Finset (Finset V)) ⊆ P := by
    intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun Z : Finset V => Z.card - 1) hsub
  rw [Finset.sum_pair hXY] at hle
  exact hle

private lemma eq_deficit_implies_other_singleton {V : Type*} [DecidableEq V]
    (P : Finset (Finset V)) (hne : ∀ X ∈ P, X.Nonempty)
    (X Y : Finset V) (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y)
    (heq : (X.card - 1) + (Y.card - 1) = P.sum (fun Z => Z.card - 1)) :
    ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Z.card = 1 := by
  intro Z hZ hZX hZY
  have hsub : ({X, Y, Z} : Finset (Finset V)) ⊆ P := by
    intro W hW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun W : Finset V => W.card - 1) hsub
  rw [Finset.sum_insert (by simp [hXY, hZX.symm]), Finset.sum_pair hZY.symm] at hle
  have hZpos := (hne Z hZ).card_pos
  omega

private lemma gc_upper_bound_general {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (hd_ge : 3 ≤ G.degree a)
    (hnd_ge : 3 ≤ Fintype.card V - G.degree a)
    (hdeg_far : ∀ u : V, u ≠ a → ¬ G.Adj a u → G.degree u ≤ 2)
    (hdom_no_a : ∀ S : Finset V, a ∉ S → dom G (S : Set V) → G.degree a ≤ S.card)
    (hpartner_a : ∀ B : Finset V, a ∉ B → dom G ((insert a B : Finset V) : Set V) → 2 ≤ B.card)
    (hdeg_nbr : ∀ w : V, G.Adj a w → G.degree w < Fintype.card V - G.degree a)
    (hfar_or_leaf : (2 * G.degree a < Fintype.card V) ∨
      ∃ l : V, G.Adj a l ∧ ∀ x : V, G.Adj l x → x = a)
    (hNw_not_dom : ∀ w : V, w ≠ a → ¬ dom G {x : V | G.Adj w x})
    (hNa_sub_not_dom : ∀ v0 : V, G.Adj a v0 → ¬ dom G {x : V | G.Adj a x ∧ x ≠ v0}) :
    ∀ blocks : Set (Set V), isGCP G blocks →
      bCount blocks ≤ Nat.card V - Nat.card {v : V // G.Adj a v} + 1 := by
  classical
  intro blocks ⟨hpart, hpartner⟩
  have hn_eq : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hd_eq : Nat.card {v : V // G.Adj a v} = G.degree a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hn_eq, hd_eq]
  rcases partition_finset_sum blocks hpart with ⟨P, hP_ne, hP_mem, hP_surj, hP_disj, hP_card, hP_sum⟩
  rw [← hP_card]
  by_contra hgt
  push Not at hgt
  set n := Fintype.card V
  set d := G.degree a
  have hm_ge : n - d + 2 ≤ P.card := hgt
  have hdef_sum := deficit_sum P hP_ne
  rw [hP_sum] at hdef_sum
  have hdef_le : P.sum (fun Z => Z.card - 1) ≤ d - 2 := by omega
  have hP_partner : ∀ X ∈ P, ∃ Y ∈ P, Y ≠ X ∧ ¬ gdom G (X : Set V) ∧ gdom G ((X ∪ Y : Finset V) : Set V) := by
    intro X hX
    rcases hpartner (X : Set V) (hP_mem X hX) with ⟨BS, hBS, hBA, _, hngA, _, hgd⟩
    rcases hP_surj BS hBS with ⟨Y, hY, hYS⟩
    refine ⟨Y, hY, ?_, hngA, ?_⟩
    · intro heq; subst heq; exact hBA hYS.symm
    · rw [Finset.coe_union, hYS]; exact hgd
  rcases hpart.2 a with ⟨AS, ⟨hAS, haAS⟩, _⟩
  rcases hP_surj AS hAS with ⟨A, hA, hAS_eq⟩
  have haA : a ∈ A := by rw [← Finset.mem_coe, hAS_eq]; exact haAS
  rcases hP_partner A hA with ⟨_, _, _, hA_ngdom, _⟩
  have hA_ndom : ¬ dom G (A : Set V) := by
    intro hAdom
    have hAncomp : ¬ dom Gᶜ (A : Set V) := fun hc => hA_ngdom ⟨hAdom, hc⟩
    have hex_w : ∃ w : V, w ∉ A ∧ ∀ x ∈ A, G.Adj w x := by
      by_contra hall; push Not at hall
      apply hAncomp; intro v
      by_cases hv : v ∈ A
      · exact Or.inl hv
      · rcases hall v hv with ⟨x, hxA, hnadj⟩
        exact Or.inr ⟨x, hxA, ⟨fun h => hv (h ▸ hxA), hnadj⟩⟩
    rcases hex_w with ⟨w, hwA, hw_adj⟩
    have hwa : w ≠ a := fun h => hwA (h ▸ haA)
    apply hNw_not_dom w hwa
    intro v
    rcases hAdom v with hvA | ⟨x, hxA, hadj⟩
    · exact Or.inl (hw_adj v hvA)
    · exact Or.inr ⟨x, hw_adj x hxA, hadj⟩
  have hex_u : ∃ u : V, u ∉ A ∧ ∀ x ∈ A, ¬ G.Adj u x := by
    by_contra hall
    push Not at hall
    apply hA_ndom
    intro v
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · rcases hall v hv with ⟨x, hxA, hadj⟩
      exact Or.inr ⟨x, hxA, hadj⟩
  rcases hex_u with ⟨u, huA, hu_nadj⟩
  have hua : u ≠ a := fun h => huA (h ▸ haA)
  have hu_nadj_a : ¬ G.Adj a u := fun h => hu_nadj a haA (G.adj_symm h)
  have hdu_le : G.degree u ≤ 2 := hdeg_far u hua hu_nadj_a
  let Nu : Finset V := insert u (G.neighborFinset u)
  have hNu_card : Nu.card ≤ 3 := by
    calc Nu.card ≤ (G.neighborFinset u).card + 1 := Finset.card_insert_le _ _
    _ = G.degree u + 1 := rfl
    _ ≤ 3 := by omega
  have hex_X : ∃ X ∈ P, X ≠ A ∧ Disjoint X Nu := by
    let hit : Finset (Finset V) := (P.erase A).filter (fun X => (X ∩ Nu).Nonempty)
    have hhit_le : hit.card ≤ Nu.card := by
      have hex_f : ∀ X ∈ hit, ∃ v ∈ Nu, v ∈ X := by
        intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨v, hv⟩
        exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
      choose f hf using hex_f
      refine Finset.card_le_card_of_injOn (fun X => if h : X ∈ hit then f X h else a)
        (fun X hX => by
          have hX' : X ∈ hit := Finset.mem_coe.mp hX
          simp only [hX', ↓reduceDIte, Finset.mem_coe]
          exact (hf X hX').1) ?_
      intro X1 hX1 X2 hX2 hfeq
      have hX1' : X1 ∈ hit := Finset.mem_coe.mp hX1
      have hX2' : X2 ∈ hit := Finset.mem_coe.mp hX2
      simp only [hX1', hX2', ↓reduceDIte] at hfeq
      have hX1P : X1 ∈ P := Finset.mem_of_mem_erase (Finset.mem_filter.mp hX1').1
      have hX2P : X2 ∈ P := Finset.mem_of_mem_erase (Finset.mem_filter.mp hX2').1
      by_contra hne
      have hdisj := hP_disj X1 hX1P X2 hX2P hne
      exact Finset.disjoint_left.mp hdisj (hf X1 hX1').2 (hfeq ▸ (hf X2 hX2').2)
    have herase_card : (P.erase A).card = P.card - 1 := Finset.card_erase_of_mem hA
    have hlt : hit.card < (P.erase A).card := by omega
    have hne : ((P.erase A) \ hit).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : P.erase A ⊆ hit := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hne with ⟨X, hX⟩
    rw [Finset.mem_sdiff] at hX
    have hXP : X ∈ P := Finset.mem_of_mem_erase hX.1
    have hXA : X ≠ A := (Finset.mem_erase.mp hX.1).1
    have hnot_hit : ¬ (X ∩ Nu).Nonempty := by
      intro hne'
      exact hX.2 (Finset.mem_filter.mpr ⟨hX.1, hne'⟩)
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hnot_hit
    exact ⟨X, hXP, hXA, hnot_hit⟩
  rcases hex_X with ⟨X, hX, hXA, hX_disj_Nu⟩
  rcases hP_partner X hX with ⟨Y, hY, hYX, _, hXY_gdom⟩
  have hYA : Y ≠ A := by
    intro hYA
    rw [hYA] at hXY_gdom
    rcases hXY_gdom.1 u with huXY | ⟨w, hwXY, hadj⟩
    · rcases Finset.mem_union.mp huXY with huX | huA'
      · exact Finset.disjoint_left.mp hX_disj_Nu huX (Finset.mem_insert_self u _)
      · exact huA huA'
    · rcases Finset.mem_union.mp hwXY with hwX | hwA
      · exact Finset.disjoint_left.mp hX_disj_Nu hwX
          (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u w).mpr hadj))
      · exact hu_nadj w hwA hadj
  have ha_not_XY : a ∉ X ∪ Y := by
    intro haXY
    rcases Finset.mem_union.mp haXY with haX | haY
    · exact Finset.disjoint_left.mp (hP_disj X hX A hA hXA) haX haA
    · exact Finset.disjoint_left.mp (hP_disj Y hY A hA hYA) haY haA
  have hXY_card_ge : d ≤ (X ∪ Y).card := hdom_no_a (X ∪ Y) ha_not_XY hXY_gdom.1
  have hXY_disj : Disjoint X Y := hP_disj X hX Y hY hYX.symm
  have hXY_add : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY_disj
  have hXY_def := two_blocks_card_le P X Y hX hY hYX.symm
  have hXpos := (hP_ne X hX).card_pos
  have hYpos := (hP_ne Y hY).card_pos
  have hXY_eq_d : X.card + Y.card = d := by omega
  have hdef_eq : (X.card - 1) + (Y.card - 1) = P.sum (fun Z => Z.card - 1) := by omega
  have hother_sing : ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Z.card = 1 :=
    eq_deficit_implies_other_singleton P hP_ne X Y hX hY hYX.symm hdef_eq
  have hA_card : A.card = 1 := hother_sing A hA hXA.symm hYA.symm
  have hA_eq : A = {a} := Finset.card_eq_one.mp hA_card |>.elim fun x hx => by
    have : a = x := Finset.mem_singleton.mp (hx ▸ haA)
    rw [hx, this]
  rcases hP_partner A hA with ⟨B, hB, hBA, _, hAB_gdom⟩
  have ha_not_B : a ∉ B := fun haB => Finset.disjoint_left.mp (hP_disj A hA B hB hBA.symm) haA haB
  have hAB_eq : A ∪ B = insert a B := by rw [hA_eq, Finset.singleton_union]
  have hB_ge2 : 2 ≤ B.card := hpartner_a B ha_not_B (hAB_eq ▸ hAB_gdom.1)
  have hB_XY : B = X ∨ B = Y := by
    by_contra h
    push Not at h
    have := hother_sing B hB h.1 h.2
    omega
  have hex_Z : ∃ Z ∈ P, Z ≠ A ∧ Z ≠ X ∧ Z ≠ Y := by
    have hcard_3 : ({A, X, Y} : Finset (Finset V)).card ≤ 3 := by
      calc ({A, X, Y} : Finset (Finset V)).card ≤ ({X, Y} : Finset (Finset V)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by rw [Finset.card_pair hYX.symm]
    have hne : (P \ {A, X, Y}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hne with ⟨Z, hZ⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hZ
    push Not at hZ
    exact ⟨Z, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2⟩
  rcases hex_Z with ⟨Z, hZ, hZA, hZX, hZY⟩
  have hZ_card : Z.card = 1 := hother_sing Z hZ hZX hZY
  rcases hP_partner Z hZ with ⟨W, hW, hWZ, _, hZW_gdom⟩
  have hWA : W ≠ A := by
    intro hWA
    rw [hWA] at hZW_gdom
    have ha_not_Z : a ∉ Z := fun haZ => Finset.disjoint_left.mp (hP_disj A hA Z hZ hZA.symm) haA haZ
    have hZA_eq : Z ∪ A = insert a Z := by rw [hA_eq, Finset.union_comm, Finset.singleton_union]
    have := hpartner_a Z ha_not_Z (hZA_eq ▸ hZW_gdom.1)
    omega
  have ha_not_ZW : a ∉ Z ∪ W := by
    intro haZW
    rcases Finset.mem_union.mp haZW with haZ | haW
    · exact Finset.disjoint_left.mp (hP_disj Z hZ A hA hZA) haZ haA
    · exact Finset.disjoint_left.mp (hP_disj W hW A hA hWA) haW haA
  have hZW_ge_d : d ≤ (Z ∪ W).card := hdom_no_a (Z ∪ W) ha_not_ZW hZW_gdom.1
  have hZW_add : (Z ∪ W).card = Z.card + W.card := Finset.card_union_of_disjoint (hP_disj Z hZ W hW hWZ.symm)
  have hW_ge : d - 1 ≤ W.card := by omega
  have hW_XY : W = X ∨ W = Y := by
    by_contra h; push Not at h
    have := hother_sing W hW h.1 h.2
    omega
  have hW_eq_B : W = B := by
    rcases hB_XY with hBX | hBY <;> rcases hW_XY with hWX | hWY
    · exact hWX.trans hBX.symm
    · rw [hBX] at hB_ge2; rw [hWY] at hW_ge; omega
    · rw [hBY] at hB_ge2; rw [hWX] at hW_ge; omega
    · exact hWY.trans hBY.symm
  have hB_card : B.card = d - 1 := by
    rw [← hW_eq_B]
    rcases hW_XY with hWX | hWY
    · rw [hWX] at hW_ge ⊢; omega
    · rw [hWY] at hW_ge ⊢; omega
  have hall_other_sing : ∀ U ∈ P, U ≠ B → U.card = 1 := by
    intro U hU hUB
    rcases hB_XY with hBX | hBY
    · by_cases hUY : U = Y
      · rw [hUY]; rw [hBX] at hB_card; omega
      · exact hother_sing U hU (hBX ▸ hUB) hUY
    · by_cases hUX : U = X
      · rw [hUX]; rw [hBY] at hB_card; omega
      · exact hother_sing U hU hUX (hBY ▸ hUB)
  have hv_sing_partner_B : ∀ v : V, v ∉ B → gdom G ((insert v B : Finset V) : Set V) := by
    intro v hvB
    rcases hpart.2 v with ⟨VS, ⟨hVS, hvVS⟩, _⟩
    rcases hP_surj VS hVS with ⟨U, hU, hUS⟩
    have hvU : v ∈ U := by rw [← Finset.mem_coe, hUS]; exact hvVS
    have hUB : U ≠ B := fun h => hvB (h ▸ hvU)
    have hU_card : U.card = 1 := hall_other_sing U hU hUB
    have hU_eq : U = {v} := Finset.card_eq_one.mp hU_card |>.elim fun x hx => by
      have : v = x := Finset.mem_singleton.mp (hx ▸ hvU)
      rw [hx, this]
    rcases hP_partner U hU with ⟨Q, hQ, hQU, _, hUQ_gdom⟩
    have hQB : Q = B := by
      by_contra hQB
      have hQ_card : Q.card = 1 := hall_other_sing Q hQ hQB
      by_cases hQA : Q = A
      · rw [hQA] at hUQ_gdom
        have hUA : U ≠ A := fun h => hQU (hQA.trans h.symm)
        have ha_not_U : a ∉ U := fun haU => Finset.disjoint_left.mp (hP_disj A hA U hU hUA.symm) haA haU
        have hUA_eq : U ∪ A = insert a U := by rw [hA_eq, Finset.union_comm, Finset.singleton_union]
        have := hpartner_a U ha_not_U (hUA_eq ▸ hUQ_gdom.1)
        omega
      · by_cases hUA : U = A
        · rw [hUA] at hUQ_gdom
          have ha_not_Q : a ∉ Q := fun haQ => Finset.disjoint_left.mp (hP_disj A hA Q hQ (Ne.symm hQA)) haA haQ
          have hAQ_eq : A ∪ Q = insert a Q := by rw [hA_eq, Finset.singleton_union]
          have := hpartner_a Q ha_not_Q (hAQ_eq ▸ hUQ_gdom.1)
          omega
        · have ha_not_UQ : a ∉ U ∪ Q := by
            intro haUQ
            rcases Finset.mem_union.mp haUQ with haU | haQ
            · exact Finset.disjoint_left.mp (hP_disj U hU A hA hUA) haU haA
            · exact Finset.disjoint_left.mp (hP_disj Q hQ A hA hQA) haQ haA
          have hge := hdom_no_a (U ∪ Q) ha_not_UQ hUQ_gdom.1
          have hadd := Finset.card_union_of_disjoint (hP_disj U hU Q hQ hQU.symm)
          omega
    rw [hQB, hU_eq, Finset.singleton_union] at hUQ_gdom
    exact hUQ_gdom
  rcases hP_partner B hB with ⟨_, _, _, hB_ngdom, _⟩
  by_cases hB_dom : dom G (B : Set V)
  · have hB_ncomp : ¬ dom Gᶜ (B : Set V) := fun hc => hB_ngdom ⟨hB_dom, hc⟩
    have hex_w : ∃ w : V, w ∉ B ∧ ∀ x ∈ B, G.Adj w x := by
      by_contra hall; push Not at hall
      apply hB_ncomp; intro v
      by_cases hv : v ∈ B
      · exact Or.inl hv
      · rcases hall v hv with ⟨x, hxB, hnadj⟩
        exact Or.inr ⟨x, hxB, ⟨fun h => hv (h ▸ hxB), hnadj⟩⟩
    rcases hex_w with ⟨w, hwB, hw_adj⟩
    by_cases hwa : w = a
    · rw [hwa] at hw_adj
      have hB_sub : B ⊆ G.neighborFinset a := fun x hx => (SimpleGraph.mem_neighborFinset G a x).mpr (hw_adj x hx)
      have hdiff_ne : (G.neighborFinset a \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        change d ≤ B.card at this
        omega
      rcases hdiff_ne with ⟨v0, hv0⟩
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hv0
      apply hNa_sub_not_dom v0 hv0.1
      intro x
      rcases hB_dom x with hxB | ⟨y, hyB, hadj⟩
      · exact Or.inl ⟨hw_adj x hxB, fun h => hv0.2 (h ▸ hxB)⟩
      · exact Or.inr ⟨y, ⟨hw_adj y hyB, fun h => hv0.2 (h ▸ hyB)⟩, hadj⟩
    · apply hNw_not_dom w hwa
      intro x
      rcases hB_dom x with hxB | ⟨y, hyB, hadj⟩
      · exact Or.inl (hw_adj x hxB)
      · exact Or.inr ⟨y, hw_adj y hyB, hadj⟩
  · have hex_w : ∃ w : V, w ∉ B ∧ ∀ x ∈ B, ¬ G.Adj w x := by
      by_contra hall; push Not at hall
      apply hB_dom; intro v
      by_cases hv : v ∈ B
      · exact Or.inl hv
      · rcases hall v hv with ⟨x, hxB, hadj⟩
        exact Or.inr ⟨x, hxB, hadj⟩
    rcases hex_w with ⟨w, hwB, hw_nadj⟩
    have hcomp_sub : Bᶜ ⊆ insert w (G.neighborFinset w) := by
      intro v hv
      rw [Finset.mem_compl] at hv
      have hgd := (hv_sing_partner_B v hv).1 w
      rcases hgd with hwvB | ⟨y, hy, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hwvB
        rcases hwvB with rfl | hwB'
        · exact Finset.mem_insert_self _ _
        · exact (hwB hwB').elim
      · rw [Finset.mem_coe, Finset.mem_insert] at hy
        rcases hy with rfl | hyB
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G w y).mpr hadj)
        · exact (hw_nadj y hyB hadj).elim
    have hNw_sub : insert w (G.neighborFinset w) ⊆ Bᶜ := by
      intro v hv
      rw [Finset.mem_compl]
      intro hvB
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hvN
      · exact hwB hvB
      · exact hw_nadj v hvB ((SimpleGraph.mem_neighborFinset G w v).mp hvN)
    have hBc_eq : Bᶜ = insert w (G.neighborFinset w) := Finset.Subset.antisymm hcomp_sub hNw_sub
    have hBc_card : Bᶜ.card = n - (d - 1) := by
      rw [Finset.card_compl, hB_card]
    have hNw_card : (insert w (G.neighborFinset w)).card = G.degree w + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])]
      rfl
    rw [hBc_eq, hNw_card] at hBc_card
    have hdeg_w : G.degree w = n - d := by omega
    have ha_in_Bc : a ∈ Bᶜ := Finset.mem_compl.mpr ha_not_B
    rw [hBc_eq, Finset.mem_insert] at ha_in_Bc
    rcases ha_in_Bc with haw_eq | haw
    · rw [← haw_eq] at hdeg_w hBc_eq
      rcases hfar_or_leaf with h2d | ⟨l, hal, hl_leaf⟩
      · change d = n - d at hdeg_w; omega
      · have hl_not_B : l ∉ B := by
          have : l ∈ Bᶜ := by rw [hBc_eq]; exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G a l).mpr hal)
          exact Finset.mem_compl.mp this
        have hex_v : ∃ v : V, G.Adj a v ∧ v ≠ l := by
          have hcard : (G.neighborFinset a \ {l}).card ≥ 2 := by
            have := Finset.card_sdiff_add_card_inter (G.neighborFinset a) {l}
            have hle : (G.neighborFinset a ∩ {l}).card ≤ 1 := by
              calc (G.neighborFinset a ∩ {l}).card ≤ ({l} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
              _ = 1 := Finset.card_singleton l
            change (G.neighborFinset a \ {l}).card + (G.neighborFinset a ∩ {l}).card = d at this
            omega
          have hne : (G.neighborFinset a \ {l}).Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨v, hv⟩
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hv
          exact ⟨v, hv.1, hv.2⟩
        rcases hex_v with ⟨v, hav, hvl⟩
        have hv_not_B : v ∉ B := by
          have : v ∈ Bᶜ := by rw [hBc_eq]; exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G a v).mpr hav)
          exact Finset.mem_compl.mp this
        have hdom_l := (hv_sing_partner_B v hv_not_B).1 l
        rcases hdom_l with hl | ⟨y, hy, hadj⟩
        · rw [Finset.mem_coe, Finset.mem_insert] at hl
          rcases hl with hlv | hlB
          · exact hvl hlv.symm
          · exact hl_not_B hlB
        · have hya : y = a := hl_leaf y hadj
          rw [hya] at hy
          rw [Finset.mem_coe, Finset.mem_insert] at hy
          rcases hy with hav' | haB'
          · exact G.loopless.irrefl a (hav' ▸ hav)
          · exact ha_not_B haB'
    · have hadj_aw : G.Adj a w := G.adj_symm ((SimpleGraph.mem_neighborFinset G w a).mp haw)
      have hlt := hdeg_nbr w hadj_aw
      omega


private abbrev UVertex (cl ec k : ℕ) (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ) :=
  Fin (cl + ec) ⊕ (Fin k ⊕ ((Σ i : Fin (cl + ec), Fin (dl i)) ⊕ (Σ j : Fin k, Fin (cl_arr j))))

private def uOriented (cl ec : ℕ) (center : Fin (cl + ec)) (k : ℕ)
    (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ)
    (x y : UVertex cl ec k dl cl_arr) : Prop :=
  match x, y with
  | Sum.inl i, Sum.inl j =>
      (i.val < cl ∧ j.val < cl ∧ (j.val = i.val + 1 ∨ (i.val + 1 = cl ∧ j.val = 0))) ∨
      (cl ≤ i.val ∧ j.val = 0)
  | Sum.inl i, Sum.inr (Sum.inl _) => i = center
  | Sum.inl i, Sum.inr (Sum.inr (Sum.inl leaf)) => i = leaf.1
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr leaf)) => j = leaf.1
  | _, _ => False

private def uGraph (cl ec : ℕ) (center : Fin (cl + ec)) (k : ℕ)
    (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ) :
    SimpleGraph (UVertex cl ec k dl cl_arr) where
  Adj x y := x ≠ y ∧ (uOriented cl ec center k dl cl_arr x y ∨ uOriented cl ec center k dl cl_arr y x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma card_subset_plus_hits {V : Type*} [DecidableEq V]
    (S D : Finset V) (m : ℕ) (F : Fin m → Finset V)
    (hDS : D ⊆ S)
    (hdisjD : ∀ r : Fin m, Disjoint D (F r))
    (hdisjF : Pairwise (fun r1 r2 => Disjoint (F r1) (F r2)))
    (hhit : ∀ r : Fin m, (S ∩ F r).Nonempty) :
    D.card + m ≤ S.card := by
  classical
  have hex : ∀ r : Fin m, ∃ v ∈ S, v ∈ F r := fun r =>
    let ⟨v, hv⟩ := hhit r
    ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
  choose f hf using hex
  let T : Finset V := Finset.univ.image f
  have hT_sub : T ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact (hf r).1
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r1 r2 heq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjF hne) (hf r1).2 (heq ▸ (hf r2).2)
  have hDT_disj : Disjoint D T := by
    rw [Finset.disjoint_right]
    intro v hvT hvD
    rcases Finset.mem_image.mp hvT with ⟨r, _, rfl⟩
    exact Finset.disjoint_left.mp (hdisjD r) hvD (hf r).2
  calc D.card + m = D.card + T.card := by rw [hT_card]
    _ = (D ∪ T).card := (Finset.card_union_of_disjoint hDT_disj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.union_subset hDS hT_sub)

private lemma uVertex_card (cl ec k : ℕ) (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ) :
    Fintype.card (UVertex cl ec k dl cl_arr) =
      (cl + ec) + k + (∑ i : Fin (cl + ec), dl i) + (∑ j : Fin k, cl_arr j) := by
  simp only [UVertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  omega

private lemma uSum_cl_ge (k : ℕ) (cl_arr : Fin k → ℕ) (hcl : ∀ j, 0 < cl_arr j) :
    k ≤ ∑ j : Fin k, cl_arr j := by
  calc k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j : Fin k, cl_arr j := Finset.sum_le_sum fun j _ => hcl j

private lemma uSum_cl_ge_one (k : ℕ) (cl_arr : Fin k → ℕ) (hcl : ∀ j, 0 < cl_arr j) (j0 : Fin k) :
    cl_arr j0 + (k - 1) ≤ ∑ j : Fin k, cl_arr j := by
  have h1 := Finset.add_sum_erase Finset.univ cl_arr (Finset.mem_univ j0)
  have h2 : k - 1 ≤ ∑ j ∈ Finset.univ.erase j0, cl_arr j := by
    calc k - 1 = ∑ _j ∈ Finset.univ.erase j0, 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
          simp
      _ ≤ ∑ j ∈ Finset.univ.erase j0, cl_arr j := Finset.sum_le_sum fun j _ => hcl j
  omega

private lemma uAdj_dleaf_iff {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (leaf : Σ i : Fin (cl + ec), Fin (dl i)) (x : UVertex cl ec k dl cl_arr) :
    (uGraph cl ec center k dl cl_arr).Adj (Sum.inr (Sum.inr (Sum.inl leaf))) x ↔ x = Sum.inl leaf.1 := by
  constructor
  · intro ⟨_, hor⟩
    cases x with
    | inl i =>
      rcases hor with h | h
      · exact False.elim h
      · exact congrArg Sum.inl h
    | inr r =>
      rcases r with j | (l | l) <;> rcases hor with h | h <;> exact False.elim h
  · rintro rfl
    exact ⟨by simp, Or.inr rfl⟩

private lemma uAdj_cleaf_iff {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (leaf : Σ j : Fin k, Fin (cl_arr j)) (x : UVertex cl ec k dl cl_arr) :
    (uGraph cl ec center k dl cl_arr).Adj (Sum.inr (Sum.inr (Sum.inr leaf))) x ↔
      x = Sum.inr (Sum.inl leaf.1) := by
  constructor
  · intro ⟨_, hor⟩
    cases x with
    | inl i => rcases hor with h | h <;> exact False.elim h
    | inr r =>
      rcases r with j | (l | l)
      · rcases hor with h | h
        · exact False.elim h
        · exact congrArg (fun z => Sum.inr (Sum.inl z)) h
      · rcases hor with h | h <;> exact False.elim h
      · rcases hor with h | h <;> exact False.elim h
  · rintro rfl
    exact ⟨by simp, Or.inr rfl⟩

private lemma uAdj_child_iff {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (j : Fin k) (x : UVertex cl ec k dl cl_arr) :
    (uGraph cl ec center k dl cl_arr).Adj (Sum.inr (Sum.inl j)) x ↔
      x = Sum.inl center ∨ ∃ t : Fin (cl_arr j), x = Sum.inr (Sum.inr (Sum.inr ⟨j, t⟩)) := by
  constructor
  · intro ⟨_, hor⟩
    cases x with
    | inl i =>
      rcases hor with h | h
      · exact False.elim h
      · exact Or.inl (congrArg Sum.inl h)
    | inr r =>
      rcases r with j' | (l | l)
      · rcases hor with h | h <;> exact False.elim h
      · rcases hor with h | h <;> exact False.elim h
      · rcases hor with h | h
        · rcases l with ⟨j', t⟩
          change j = j' at h
          subst h
          exact Or.inr ⟨t, rfl⟩
        · exact False.elim h
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨by simp, Or.inr rfl⟩
    · exact ⟨by simp, Or.inl rfl⟩

private lemma uDeg_dleaf {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    [DecidableRel (uGraph cl ec center k dl cl_arr).Adj]
    (leaf : Σ i : Fin (cl + ec), Fin (dl i)) :
    (uGraph cl ec center k dl cl_arr).degree (Sum.inr (Sum.inr (Sum.inl leaf))) = 1 := by
  have h : (uGraph cl ec center k dl cl_arr).neighborFinset (Sum.inr (Sum.inr (Sum.inl leaf))) =
      {Sum.inl leaf.1} := by
    ext x
    simp [SimpleGraph.mem_neighborFinset, uAdj_dleaf_iff]
  change ((uGraph cl ec center k dl cl_arr).neighborFinset _).card = 1
  rw [h, Finset.card_singleton]

private lemma uDeg_cleaf {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    [DecidableRel (uGraph cl ec center k dl cl_arr).Adj]
    (leaf : Σ j : Fin k, Fin (cl_arr j)) :
    (uGraph cl ec center k dl cl_arr).degree (Sum.inr (Sum.inr (Sum.inr leaf))) = 1 := by
  have h : (uGraph cl ec center k dl cl_arr).neighborFinset (Sum.inr (Sum.inr (Sum.inr leaf))) =
      {Sum.inr (Sum.inl leaf.1)} := by
    ext x
    simp [SimpleGraph.mem_neighborFinset, uAdj_cleaf_iff]
  change ((uGraph cl ec center k dl cl_arr).neighborFinset _).card = 1
  rw [h, Finset.card_singleton]

private lemma uDeg_child {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    [DecidableRel (uGraph cl ec center k dl cl_arr).Adj]
    (j : Fin k) :
    (uGraph cl ec center k dl cl_arr).degree (Sum.inr (Sum.inl j)) = 1 + cl_arr j := by
  classical
  let G := uGraph cl ec center k dl cl_arr
  let leaves : Finset (UVertex cl ec k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (cl_arr j) => Sum.inr (Sum.inr (Sum.inr ⟨j, t⟩)))
  have hnbr : G.neighborFinset (Sum.inr (Sum.inl j)) = insert (Sum.inl center) leaves := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, leaves, G, uAdj_child_iff]
    constructor
    · rintro (rfl | ⟨t, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨t, rfl⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨t, rfl⟩
  have hnot : (Sum.inl center : UVertex cl ec k dl cl_arr) ∉ leaves := by
    simp [leaves]
  have hcard : leaves.card = cl_arr j := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 h
      injection h with h1
      injection h1 with h2
      injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  change (G.neighborFinset (Sum.inr (Sum.inl j))).card = 1 + cl_arr j
  rw [hnbr, Finset.card_insert_of_notMem hnot, hcard]
  omega

private lemma uDeg_core {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    [DecidableRel (uGraph cl ec center k dl cl_arr).Adj]
    (i : Fin (cl + ec)) :
    (uGraph cl ec center k dl cl_arr).degree (Sum.inl i) =
      (Finset.univ.filter (fun j : Fin (cl + ec) =>
        (uGraph cl ec center k dl cl_arr).Adj (Sum.inl i) (Sum.inl j))).card +
      (if i = center then k else 0) + dl i := by
  classical
  let G := uGraph cl ec center k dl cl_arr
  let S1 : Finset (UVertex cl ec k dl cl_arr) :=
    (Finset.univ.filter (fun j : Fin (cl + ec) => G.Adj (Sum.inl i) (Sum.inl j))).image Sum.inl
  let S2 : Finset (UVertex cl ec k dl cl_arr) :=
    if i = center then Finset.univ.image (fun j : Fin k => Sum.inr (Sum.inl j)) else ∅
  let S3 : Finset (UVertex cl ec k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl i) => Sum.inr (Sum.inr (Sum.inl ⟨i, t⟩)))
  have hnbr : G.neighborFinset (Sum.inl i) = S1 ∪ (S2 ∪ S3) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union]
    cases x with
    | inl j =>
      simp only [S1, S2, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact Or.inl ⟨j, h, rfl⟩
      · rintro (⟨j', hj', h⟩ | (h | ⟨_, h⟩))
        · injection h with h'; exact h' ▸ hj'
        · split_ifs at h with hic
          · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
          · exact False.elim (Finset.notMem_empty _ h)
        · cases h
    | inr r =>
      rcases r with j | (l | l)
      · simp only [S1, S2, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, hor⟩
          rcases hor with h | h
          · change i = center at h
            exact Or.inr (Or.inl (by simp [h]))
          · exact False.elim h
        · rintro (⟨_, _, h⟩ | (h | ⟨_, h⟩))
          · cases h
          · split_ifs at h with hic
            · exact ⟨by simp, Or.inl hic⟩
            · exact False.elim (Finset.notMem_empty _ h)
          · cases h
      · simp only [S1, S2, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, hor⟩
          rcases hor with h | h
          · rcases l with ⟨i', t⟩
            change i = i' at h
            subst h
            exact Or.inr (Or.inr ⟨t, rfl⟩)
          · exact False.elim h
        · rintro (⟨_, _, h⟩ | (h | ⟨t, h⟩))
          · cases h
          · split_ifs at h with hic
            · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
            · exact False.elim (Finset.notMem_empty _ h)
          · injection h with h1; injection h1 with h2; injection h2 with h3
            subst h3
            exact ⟨by simp, Or.inl rfl⟩
      · simp only [S1, S2, S3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, hor⟩; rcases hor with h | h <;> exact False.elim h
        · rintro (⟨_, _, h⟩ | (h | ⟨_, h⟩))
          · cases h
          · split_ifs at h with hic
            · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
            · exact False.elim (Finset.notMem_empty _ h)
          · cases h
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx23
    rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hx23 with hx2 | hx3
    · dsimp only [S2] at hx2
      split_ifs at hx2 with hic
      · rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
      · exact Finset.notMem_empty _ hx2
    · rcases Finset.mem_image.mp hx3 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rcases Finset.mem_image.mp hx3 with ⟨_, _, rfl⟩
    dsimp only [S2] at hx2
    split_ifs at hx2 with hic
    · rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
    · exact Finset.notMem_empty _ hx2
  have hc1 : S1.card = (Finset.univ.filter (fun j : Fin (cl + ec) => G.Adj (Sum.inl i) (Sum.inl j))).card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have hc2 : S2.card = if i = center then k else 0 := by
    dsimp only [S2]
    split_ifs with hic
    · rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; injection h with h1; injection h1
    · rfl
  have hc3 : S3.card = dl i := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 h
      injection h with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  change (G.neighborFinset (Sum.inl i)).card = _
  rw [hnbr, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hc1, hc2, hc3]
  dsimp only [G]
  omega

private lemma uSum_dl_ge_pair {m : ℕ} (dl : Fin m → ℕ) (i1 i2 : Fin m) (hne : i1 ≠ i2) :
    dl i1 + dl i2 ≤ ∑ i : Fin m, dl i := by
  have hsub : ({i1, i2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset (f := dl) hsub
  rw [Finset.sum_pair hne] at h
  exact h

private lemma uSum_dl_ge_one {m : ℕ} (dl : Fin m → ℕ) (i1 : Fin m) :
    dl i1 ≤ ∑ i : Fin m, dl i :=
  Finset.single_le_sum (f := dl) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i1)

private lemma uSum_dl_ge_three {m : ℕ} (dl : Fin m → ℕ) (i1 i2 i3 : Fin m)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    dl i1 + dl i2 + dl i3 ≤ ∑ i : Fin m, dl i := by
  have hsub : ({i1, i2, i3} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset (f := dl) hsub
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h
  omega


private def coreEdge (cl ec : ℕ) (i j : Fin (cl + ec)) : Prop :=
  (i.val < cl ∧ j.val < cl ∧ (j.val = i.val + 1 ∨ (i.val + 1 = cl ∧ j.val = 0))) ∨
  (cl ≤ i.val ∧ j.val = 0)

private def coreAdj (cl ec : ℕ) (i j : Fin (cl + ec)) : Prop :=
  i ≠ j ∧ (coreEdge cl ec i j ∨ coreEdge cl ec j i)

private instance instDecCoreEdge (cl ec : ℕ) : DecidableRel (coreEdge cl ec) := fun i j => by
  unfold coreEdge; infer_instance

private instance instDecCoreAdj (cl ec : ℕ) : DecidableRel (coreAdj cl ec) := fun i j => by
  unfold coreAdj; infer_instance

private lemma uAdj_core_iff {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (i j : Fin (cl + ec)) :
    (uGraph cl ec center k dl cl_arr).Adj (Sum.inl i) (Sum.inl j) ↔ coreAdj cl ec i j := by
  simp [uGraph, uOriented, coreAdj, coreEdge]

private lemma uCoreDeg_eq {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    [DecidableRel (uGraph cl ec center k dl cl_arr).Adj]
    (i : Fin (cl + ec)) :
    (Finset.univ.filter (fun j : Fin (cl + ec) =>
      (uGraph cl ec center k dl cl_arr).Adj (Sum.inl i) (Sum.inl j))).card =
    (Finset.univ.filter (fun j : Fin (cl + ec) => coreAdj cl ec i j)).card := by
  congr 1; ext j; simp [uAdj_core_iff]

private lemma coreDeg_c5 (i : Fin 5) :
    (Finset.univ.filter (fun j : Fin 5 => coreAdj 5 0 i j)).card = 2 := by
  fin_cases i <;> decide

private lemma coreDeg_c4 (i : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => coreAdj 4 0 i j)).card = 2 := by
  fin_cases i <;> decide

private lemma coreDeg_c3 (i : Fin 3) :
    (Finset.univ.filter (fun j : Fin 3 => coreAdj 3 0 i j)).card = 2 := by
  fin_cases i <;> decide

private lemma coreDeg_off_c3 (i : Fin 4) :
    (Finset.univ.filter (fun j : Fin 4 => coreAdj 3 1 i j)).card =
      if i = 0 then 3 else if i = 3 then 1 else 2 := by
  fin_cases i <;> decide

private lemma c5_adj_0 (i : Fin 5) : coreAdj 5 0 0 i ↔ i = 1 ∨ i = 4 := by fin_cases i <;> decide
private lemma c5_adj_1 (i : Fin 5) : coreAdj 5 0 1 i ↔ i = 0 ∨ i = 2 := by fin_cases i <;> decide
private lemma c5_adj_2 (i : Fin 5) : coreAdj 5 0 2 i ↔ i = 1 ∨ i = 3 := by fin_cases i <;> decide
private lemma c5_adj_3 (i : Fin 5) : coreAdj 5 0 3 i ↔ i = 2 ∨ i = 4 := by fin_cases i <;> decide
private lemma c5_adj_4 (i : Fin 5) : coreAdj 5 0 4 i ↔ i = 3 ∨ i = 0 := by fin_cases i <;> decide

private lemma c4_adj_0 (i : Fin 4) : coreAdj 4 0 0 i ↔ i = 1 ∨ i = 3 := by fin_cases i <;> decide
private lemma c4_adj_1 (i : Fin 4) : coreAdj 4 0 1 i ↔ i = 0 ∨ i = 2 := by fin_cases i <;> decide
private lemma c4_adj_2 (i : Fin 4) : coreAdj 4 0 2 i ↔ i = 1 ∨ i = 3 := by fin_cases i <;> decide
private lemma c4_adj_3 (i : Fin 4) : coreAdj 4 0 3 i ↔ i = 2 ∨ i = 0 := by fin_cases i <;> decide

private lemma c3_adj_0 (i : Fin 3) : coreAdj 3 0 0 i ↔ i = 1 ∨ i = 2 := by fin_cases i <;> decide
private lemma c3_adj_1 (i : Fin 3) : coreAdj 3 0 1 i ↔ i = 0 ∨ i = 2 := by fin_cases i <;> decide
private lemma c3_adj_2 (i : Fin 3) : coreAdj 3 0 2 i ↔ i = 0 ∨ i = 1 := by fin_cases i <;> decide

private lemma offc3_adj_0 (i : Fin 4) : coreAdj 3 1 0 i ↔ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
private lemma offc3_adj_1 (i : Fin 4) : coreAdj 3 1 1 i ↔ i = 0 ∨ i = 2 := by fin_cases i <;> decide
private lemma offc3_adj_2 (i : Fin 4) : coreAdj 3 1 2 i ↔ i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma offc3_adj_3 (i : Fin 4) : coreAdj 3 1 3 i ↔ i = 0 := by fin_cases i <;> decide

private lemma uDom_root_leaves {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (S : Finset (UVertex cl ec k dl cl_arr))
    (hnoa : Sum.inl center ∉ S)
    (hdom : dom (uGraph cl ec center k dl cl_arr) (S : Set (UVertex cl ec k dl cl_arr))) :
    (Finset.univ.image (fun t : Fin (dl center) =>
      (Sum.inr (Sum.inr (Sum.inl ⟨center, t⟩)) : UVertex cl ec k dl cl_arr))) ⊆ S := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  rcases hdom (Sum.inr (Sum.inr (Sum.inl ⟨center, t⟩))) with hmem | ⟨w, hw, hadj⟩
  · exact hmem
  · rw [uAdj_dleaf_iff] at hadj
    subst hadj
    exact (hnoa hw).elim

private lemma uDom_hits_child {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex cl ec k dl cl_arr))
    (hdom : dom (uGraph cl ec center k dl cl_arr) (S : Set (UVertex cl ec k dl cl_arr)))
    (j : Fin k) :
    (S ∩ ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))} :
      Finset (UVertex cl ec k dl cl_arr))).Nonempty := by
  rcases hdom (Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))) with hmem | ⟨w, hw, hadj⟩
  · exact ⟨_, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
  · rw [uAdj_cleaf_iff] at hadj
    subst hadj
    exact ⟨_, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩

private lemma uDom_hits_dleaf {cl ec k : ℕ} {center : Fin (cl + ec)}
    {dl : Fin (cl + ec) → ℕ} {cl_arr : Fin k → ℕ}
    (S : Finset (UVertex cl ec k dl cl_arr))
    (hdom : dom (uGraph cl ec center k dl cl_arr) (S : Set (UVertex cl ec k dl cl_arr)))
    (i : Fin (cl + ec)) (hi : 0 < dl i) :
    (S ∩ ({Sum.inl i, Sum.inr (Sum.inr (Sum.inl ⟨i, ⟨0, hi⟩⟩))} :
      Finset (UVertex cl ec k dl cl_arr))).Nonempty := by
  rcases hdom (Sum.inr (Sum.inr (Sum.inl ⟨i, ⟨0, hi⟩⟩))) with hmem | ⟨w, hw, hadj⟩
  · exact ⟨_, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
  · rw [uAdj_dleaf_iff] at hadj
    subst hadj
    exact ⟨_, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩

private lemma family_c5 (supports : Set (Fin 5))
    (hsupp_sub : ∀ i ∈ supports, i = 0 ∨ i = 1 ∨ i = 4)
    (k : ℕ) (dl : Fin 5 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl : ∀ i, 0 < dl i ↔ i ∈ supports) (hcl : ∀ j, 0 < cl_arr j) :
    let G := uGraph 5 0 0 k dl cl_arr
    let root : UVertex 5 0 k dl cl_arr := Sum.inl 0
    let bound := Nat.card (UVertex 5 0 k dl cl_arr) - Nat.card {v // G.Adj root v} + 1
    (∃ blocks, isGCP G blocks ∧ bCount blocks = bound) ∧
      (∀ blocks, isGCP G blocks → bCount blocks ≤ bound) := by
  classical
  intro G root bound
  let j0 : Fin k := ⟨0, by omega⟩
  let l0 : UVertex 5 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
  have hdl2 : dl 2 = 0 := by
    by_contra h
    have := (hdl 2).mp (Nat.pos_of_ne_zero h)
    rcases hsupp_sub 2 this with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have hdl3 : dl 3 = 0 := by
    by_contra h
    have := (hdl 3).mp (Nat.pos_of_ne_zero h)
    rcases hsupp_sub 3 this with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have hdeg_root : G.degree root = 2 + k + dl 0 := by
    dsimp only [G, root]
    rw [uDeg_core, uCoreDeg_eq, coreDeg_c5]
    simp
  have hcard_V : Fintype.card (UVertex 5 0 k dl cl_arr) =
      5 + k + (∑ i : Fin 5, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 5 0 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl0 : dl 0 ≤ ∑ i : Fin 5, dl i := uSum_dl_ge_one dl 0
  have hadj01 : G.Adj root (Sum.inl 1) := (uAdj_core_iff 0 1).mpr (by decide)
  have hadj04 : G.Adj root (Sum.inl 4) := (uAdj_core_iff 0 4).mpr (by decide)
  have hadj0j0 : G.Adj root (Sum.inr (Sum.inl j0)) := ⟨by simp, Or.inl rfl⟩
  have hN_dom : dom G {x | G.Adj root x} := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact Or.inr ⟨Sum.inl 1, hadj01, hadj01⟩
      · exact Or.inl hadj01
      · exact Or.inr ⟨Sum.inl 1, hadj01, (uAdj_core_iff 2 1).mpr (by decide)⟩
      · exact Or.inr ⟨Sum.inl 4, hadj04, (uAdj_core_iff 3 4).mpr (by decide)⟩
      · exact Or.inl hadj04
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨i, t⟩
        have hi : i ∈ supports := (hdl i).mp (Nat.pos_of_ne_zero (Fin.pos t).ne')
        rcases hsupp_sub i hi with rfl | rfl | rfl
        · exact Or.inl ⟨by simp, Or.inl rfl⟩
        · exact Or.inr ⟨Sum.inl 1, hadj01, ⟨by simp, Or.inr rfl⟩⟩
        · exact Or.inr ⟨Sum.inl 4, hadj04, ⟨by simp, Or.inr rfl⟩⟩
      · rcases leaf with ⟨j, t⟩
        exact Or.inr ⟨Sum.inr (Sum.inl j), ⟨by simp, Or.inl rfl⟩, ⟨by simp, Or.inr rfl⟩⟩
  have h_no_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj u v := by
    intro v
    cases v with
    | inl i =>
      exact ⟨l0, by simp [l0], fun h => by
        have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp h; cases this⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 2, by simp, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 2)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1⟩
      · exact ⟨l0, by simp [l0], fun h => by
          have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ _).mp h; cases this⟩
      · exact ⟨Sum.inl 2, by simp, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm h); cases this⟩
  have h_no_common : ∀ u, u ≠ root → ∃ x, G.Adj root x ∧ ¬ G.Adj u x := by
    intro u hu
    cases u with
    | inl i =>
      exact ⟨Sum.inr (Sum.inl j0), hadj0j0, fun h => by
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
        · exact hu h1
        · cases h1⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 1, hadj01, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 1)).mp h with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1⟩
      · rcases leaf with ⟨i, t⟩
        by_cases hi1 : i = 1
        · exact ⟨Sum.inl 4, hadj04, fun h => by
            have := (uAdj_dleaf_iff ⟨i, t⟩ (Sum.inl 4)).mp h
            injection this with h'; dsimp only at h'; rw [hi1] at h'; exact absurd h' (by decide)⟩
        · exact ⟨Sum.inl 1, hadj01, fun h => by
            have := (uAdj_dleaf_iff ⟨i, t⟩ (Sum.inl 1)).mp h
            injection this with h'; exact hi1 h'.symm⟩
      · exact ⟨Sum.inl 1, hadj01, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp h; cases this⟩
  refine ⟨gc_lower_bound G root ⟨Sum.inl 1, hadj01⟩ hN_dom h_no_univ h_no_common, ?_⟩
  apply gc_upper_bound_general G root
  · omega
  · omega
  · intro u hua hnadj
    cases u with
    | inl i =>
      rw [uAdj_core_iff, c5_adj_0] at hnadj
      have hi23 : i = 2 ∨ i = 3 := by
        fin_cases i
        · exact (hua rfl).elim
        · exact (hnadj (Or.inl rfl)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnadj (Or.inr rfl)).elim
      rw [uDeg_core, uCoreDeg_eq, coreDeg_c5]
      rcases hi23 with rfl | rfl <;> simp [hdl2, hdl3]
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact (hnadj ⟨by simp, Or.inl rfl⟩).elim
      · rw [uDeg_dleaf]; omega
      · rw [uDeg_cleaf]; omega
  · intro S hnoa hdom
    let D : Finset (UVertex 5 0 k dl cl_arr) :=
      Finset.univ.image (fun t : Fin (dl 0) => Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)))
    have hD_card : D.card = dl 0 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro t1 t2 h
        injection h with h1; injection h1 with h2; injection h2 with h3
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
    let F' : Fin (k + 2) → Finset (UVertex 5 0 k dl cl_arr) := fun r =>
      if h : r.val < k then
        {Sum.inr (Sum.inl ⟨r.val, h⟩), Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
      else if r.val = k then
        {Sum.inl 1, Sum.inl 2} ∪ Finset.univ.image (fun t : Fin (dl 1) => Sum.inr (Sum.inr (Sum.inl ⟨1, t⟩)))
      else
        {Sum.inl 3, Sum.inl 4} ∪ Finset.univ.image (fun t : Fin (dl 4) => Sum.inr (Sum.inr (Sum.inl ⟨4, t⟩)))
    have hle := card_subset_plus_hits S D (k + 2) F'
      (uDom_root_leaves S hnoa hdom)
      (by
        intro r
        rw [Finset.disjoint_left]
        intro x hxD hxF
        rcases Finset.mem_image.mp hxD with ⟨t, _, rfl⟩
        dsimp only [F'] at hxF
        split_ifs at hxF with hr1 hr2
        · simp at hxF
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hxF
          rcases hxF with (h | h) | ⟨t', h⟩
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide)
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hxF
          rcases hxF with (h | h) | ⟨t', h⟩
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide))
      (by
        intro r1 r2 hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        dsimp only [F'] at hx1 hx2
        split_ifs at hx1 with h1a h1b <;> split_ifs at hx2 with h2a h2b
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · injection h with h1; injection h1 with h2
            exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · exact hne (Fin.ext (h1b.trans h2b.symm))
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
          rcases hx1 with (rfl | rfl) | ⟨t1, _, rfl⟩ <;> rcases hx2 with (h | h) | ⟨t2, _, h⟩
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
          rcases hx1 with (rfl | rfl) | ⟨t1, _, rfl⟩ <;> rcases hx2 with (h | h) | ⟨t2, _, h⟩
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide)
        · exact hne (Fin.ext (by omega)))
      (by
        intro r
        dsimp only [F']
        split_ifs with h1 h2
        · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
        · rcases hdom (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
          · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
          · cases w with
            | inl j =>
              rw [uAdj_core_iff, c5_adj_1] at hadj
              rcases hadj with rfl | rfl
              · exact (hnoa hw).elim
              · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
            | inr r' =>
              rcases r' with j | (leaf | leaf)
              · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                · injection h' with h''; exact absurd h'' (by decide)
                · cases h'
              · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
                injection hl with hl'
                rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
                exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨1, t⟩)), Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
              · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
        · rcases hdom (Sum.inl 4) with hmem | ⟨w, hw, hadj⟩
          · exact ⟨Sum.inl 4, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
          · cases w with
            | inl j =>
              rw [uAdj_core_iff, c5_adj_4] at hadj
              rcases hadj with rfl | rfl
              · exact ⟨Sum.inl 3, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
              · exact (hnoa hw).elim
            | inr r' =>
              rcases r' with j | (leaf | leaf)
              · rcases (uAdj_child_iff j (Sum.inl 4)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                · injection h' with h''; exact absurd h'' (by decide)
                · cases h'
              · have hl := (uAdj_dleaf_iff leaf (Sum.inl 4)).mp (G.adj_symm hadj)
                injection hl with hl'
                rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
                exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨4, t⟩)), Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
              · have := (uAdj_cleaf_iff leaf (Sum.inl 4)).mp (G.adj_symm hadj); cases this)
    rw [hD_card] at hle
    omega
  · intro B hnoa hdom
    have h1 : (B ∩ ({Sum.inr (Sum.inl j0), l0} : Finset _)).Nonempty := by
      rcases uDom_hits_child hcl (insert root B) hdom j0 with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hvB
      · simp at hv
      · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    have h2 : (B ∩ ({Sum.inl 1, Sum.inl 2, Sum.inl 3} : Finset _)).Nonempty := by
      rcases hdom (Sum.inl 2) with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with h | h
        · injection h with h'; exact absurd h' (by decide)
        · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hwB
        · rw [uAdj_core_iff] at hadj; exact absurd hadj (by decide)
        · cases w with
          | inl j =>
            rw [uAdj_core_iff, c5_adj_2] at hadj
            rcases hadj with rfl | rfl
            · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨hwB, by simp⟩⟩
            · exact ⟨Sum.inl 3, Finset.mem_inter.mpr ⟨hwB, by simp⟩⟩
          | inr r =>
            rcases r with j | (leaf | leaf)
            · rcases (uAdj_child_iff j (Sum.inl 2)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
              · injection h' with h''; exact absurd h'' (by decide)
              · cases h'
            · have hl := (uAdj_dleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm hadj)
              injection hl with hl'; rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
              have := t.isLt; omega
            · have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm hadj); cases this
    rcases h1 with ⟨v1, hv1⟩
    rcases h2 with ⟨v2, hv2⟩
    rw [Finset.mem_inter] at hv1 hv2
    have hne : v1 ≠ v2 := by
      intro heq; subst heq
      have a1 := hv1.2; have a2 := hv2.2
      simp [l0] at a1 a2
      rcases a1 with rfl | rfl <;> rcases a2 with h | h | h <;> cases h
    have hsub : ({v1, v2} : Finset _) ⊆ B := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  · intro w haw
    cases w with
    | inl i =>
      rw [uAdj_core_iff, c5_adj_0] at haw
      rw [uDeg_core, uCoreDeg_eq, coreDeg_c5]
      rcases haw with rfl | rfl
      · have hdl01 := uSum_dl_ge_pair dl 0 1 (by decide)
        simp only [show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte]; omega
      · have hdl04 := uSum_dl_ge_pair dl 0 4 (by decide)
        simp only [show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]; omega
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rw [uDeg_child]
        have := uSum_cl_ge_one k cl_arr hcl j
        omega
      · rw [uDeg_dleaf]; omega
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm haw)
        dsimp only [root] at this; cases this
  · by_cases h0 : 0 < dl 0
    · right
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, h0⟩⟩)), ⟨by simp, Or.inl rfl⟩, ?_⟩
      intro x hx
      exact (uAdj_dleaf_iff ⟨0, ⟨0, h0⟩⟩ x).mp hx
    · left
      have hdl0_zero : dl 0 = 0 := by omega
      omega
  · intro w hwa hdom
    cases w with
    | inl i =>
      rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
      · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp (G.adj_symm hmem); cases this
      · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
        subst hxj
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm hx) with h1 | ⟨_, h1⟩
        · exact hwa h1
        · cases h1
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases hdom (Sum.inl 2) with hmem | ⟨x, hx, hadj⟩
        · rcases (uAdj_child_iff j (Sum.inl 2)).mp hmem with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
        · rcases (uAdj_child_iff j x).mp hx with rfl | ⟨t, rfl⟩
          · rw [uAdj_core_iff] at hadj; exact absurd hadj (by decide)
          · have := (uAdj_cleaf_iff ⟨j, t⟩ (Sum.inl 2)).mp (G.adj_symm hadj); cases this
      · rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff leaf l0).mp hmem; dsimp only [l0] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
          subst hxj
          have := (uAdj_dleaf_iff leaf _).mp hx; cases this
      · rcases hdom (Sum.inl 2) with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp hmem; cases this
        · have hxj := (uAdj_cleaf_iff leaf x).mp hx; subst hxj
          rcases (uAdj_child_iff leaf.1 (Sum.inl 2)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
  · intro v0 hav0 hdom
    cases v0 with
    | inl i =>
      rw [uAdj_core_iff, c5_adj_0] at hav0
      rcases hav0 with rfl | rfl
      · rcases hdom (Sum.inl 2) with hmem | ⟨x, hx, hadj⟩
        · have hmem1 : G.Adj root (Sum.inl 2) := hmem.1
          rw [uAdj_core_iff] at hmem1; exact absurd hmem1 (by decide)
        · cases x with
          | inl j =>
            rw [uAdj_core_iff, c5_adj_2] at hadj
            rcases hadj with rfl | rfl
            · exact hx.2 rfl
            · have hx1 : G.Adj root (Sum.inl 3) := hx.1
              rw [uAdj_core_iff] at hx1; exact absurd hx1 (by decide)
          | inr r =>
            rcases r with j | (leaf | leaf)
            · rcases (uAdj_child_iff j (Sum.inl 2)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
              · injection h1 with h2; exact absurd h2 (by decide)
              · cases h1
            · have hl := (uAdj_dleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm hadj)
              injection hl with hl'; rcases leaf with ⟨i', t⟩; dsimp only at hl'; subst hl'
              have := t.isLt; omega
            · have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm hadj); cases this
      · rcases hdom (Sum.inl 3) with hmem | ⟨x, hx, hadj⟩
        · have hmem1 : G.Adj root (Sum.inl 3) := hmem.1
          rw [uAdj_core_iff] at hmem1; exact absurd hmem1 (by decide)
        · cases x with
          | inl j =>
            rw [uAdj_core_iff, c5_adj_3] at hadj
            rcases hadj with rfl | rfl
            · have hx1 : G.Adj root (Sum.inl 2) := hx.1
              rw [uAdj_core_iff] at hx1; exact absurd hx1 (by decide)
            · exact hx.2 rfl
          | inr r =>
            rcases r with j | (leaf | leaf)
            · rcases (uAdj_child_iff j (Sum.inl 3)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
              · injection h1 with h2; exact absurd h2 (by decide)
              · cases h1
            · have hl := (uAdj_dleaf_iff leaf (Sum.inl 3)).mp (G.adj_symm hadj)
              injection hl with hl'; rcases leaf with ⟨i', t⟩; dsimp only at hl'; subst hl'
              have := t.isLt; omega
            · have := (uAdj_cleaf_iff leaf (Sum.inl 3)).mp (G.adj_symm hadj); cases this
    | inr r =>
      rcases r with j | (leaf | leaf)
      · let lj : UVertex 5 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))
        rcases hdom lj with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ x).mp hadj
          exact hx.2 hxj
      · rcases hdom (Sum.inr (Sum.inr (Sum.inl leaf))) with hmem | ⟨x, hx, hadj⟩
        · exact hmem.2 rfl
        · rw [uAdj_dleaf_iff] at hadj; subst hadj
          have h1 := (uAdj_dleaf_iff leaf root).mp (G.adj_symm hav0)
          exact G.loopless.irrefl _ (h1 ▸ hx.1)
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm hav0)
        dsimp only [root] at this; cases this

private lemma family_c4 (supports : Set (Fin 4))
    (hsupp_sub : ∀ i ∈ supports, i = 0 ∨ i = 1 ∨ i = 3)
    (h3 : (3 : Fin 4) ∈ supports)
    (k : ℕ) (dl : Fin 4 → ℕ) (cl_arr : Fin k → ℕ)
    (hk_or : 1 ≤ k ∨ ((0 : Fin 4) ∈ supports ∧ (1 : Fin 4) ∈ supports))
    (hdl : ∀ i, 0 < dl i ↔ i ∈ supports) (hcl : ∀ j, 0 < cl_arr j) :
    let G := uGraph 4 0 0 k dl cl_arr
    let root : UVertex 4 0 k dl cl_arr := Sum.inl 0
    let bound := Nat.card (UVertex 4 0 k dl cl_arr) - Nat.card {v // G.Adj root v} + 1
    (∃ blocks, isGCP G blocks ∧ bCount blocks = bound) ∧
      (∀ blocks, isGCP G blocks → bCount blocks ≤ bound) := by
  classical
  intro G root bound
  have hdl3 : 0 < dl 3 := (hdl 3).mpr h3
  let d3 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨3, ⟨0, hdl3⟩⟩))
  have hdl2 : dl 2 = 0 := by
    by_contra h
    have := (hdl 2).mp (Nat.pos_of_ne_zero h)
    rcases hsupp_sub 2 this with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have hdeg_root : G.degree root = 2 + k + dl 0 := by
    dsimp only [G, root]
    rw [uDeg_core, uCoreDeg_eq, coreDeg_c4]
    simp
  have hcard_V : Fintype.card (UVertex 4 0 k dl cl_arr) =
      4 + k + (∑ i : Fin 4, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 4 0 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl03 : dl 0 + dl 3 ≤ ∑ i : Fin 4, dl i := uSum_dl_ge_pair dl 0 3 (by decide)
  have hsum_dl013 : dl 0 + dl 1 + dl 3 ≤ ∑ i : Fin 4, dl i :=
    uSum_dl_ge_three dl 0 1 3 (by decide) (by decide) (by decide)
  have hadj01 : G.Adj root (Sum.inl 1) := (uAdj_core_iff 0 1).mpr (by decide)
  have hadj03 : G.Adj root (Sum.inl 3) := (uAdj_core_iff 0 3).mpr (by decide)
  have hN_dom : dom G {x | G.Adj root x} := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact Or.inr ⟨Sum.inl 1, hadj01, hadj01⟩
      · exact Or.inl hadj01
      · exact Or.inr ⟨Sum.inl 1, hadj01, (uAdj_core_iff 2 1).mpr (by decide)⟩
      · exact Or.inl hadj03
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨i, t⟩
        have hi : i ∈ supports := (hdl i).mp (Nat.pos_of_ne_zero (Fin.pos t).ne')
        rcases hsupp_sub i hi with rfl | rfl | rfl
        · exact Or.inl ⟨by simp, Or.inl rfl⟩
        · exact Or.inr ⟨Sum.inl 1, hadj01, ⟨by simp, Or.inr rfl⟩⟩
        · exact Or.inr ⟨Sum.inl 3, hadj03, ⟨by simp, Or.inr rfl⟩⟩
      · rcases leaf with ⟨j, t⟩
        exact Or.inr ⟨Sum.inr (Sum.inl j), ⟨by simp, Or.inl rfl⟩, ⟨by simp, Or.inr rfl⟩⟩
  have h_no_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj u v := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact ⟨Sum.inl 2, by simp, fun h => by rw [uAdj_core_iff] at h; exact absurd h (by decide)⟩
      · exact ⟨d3, by simp [d3], fun h => by
          have := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ (Sum.inl 1)).mp h
          injection this with h1; dsimp only at h1; exact absurd h1 (by decide)⟩
      · exact ⟨Sum.inl 0, by simp, fun h => by rw [uAdj_core_iff] at h; exact absurd h (by decide)⟩
      · exact ⟨Sum.inl 1, by simp, fun h => by rw [uAdj_core_iff] at h; exact absurd h (by decide)⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 2, by simp, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 2)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1⟩
      · by_cases h3i : leaf.1 = 3
        · exact ⟨Sum.inl 1, by simp, fun h => by
            have := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm h)
            injection this with h1; rw [h3i] at h1; exact absurd h1 (by decide)⟩
        · exact ⟨d3, by
            intro heq; dsimp only [d3] at heq
            injection heq with h1; injection h1 with h2; injection h2 with h3'
            exact h3i (Sigma.mk.inj_iff.mp h3').1.symm,
            fun h => by
            have := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ _).mp h; cases this⟩
      · exact ⟨Sum.inl 2, by simp, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp (G.adj_symm h); cases this⟩
  have h_no_common : ∀ u, u ≠ root → ∃ x, G.Adj root x ∧ ¬ G.Adj u x := by
    intro u hu
    rcases hk_or with hk | ⟨h0s, _⟩
    · let j0 : Fin k := ⟨0, by omega⟩
      have hadj0j0 : G.Adj root (Sum.inr (Sum.inl j0)) := ⟨by simp, Or.inl rfl⟩
      cases u with
      | inl i =>
        exact ⟨Sum.inr (Sum.inl j0), hadj0j0, fun h => by
          rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
          · exact hu h1
          · cases h1⟩
      | inr r =>
        rcases r with j | (leaf | leaf)
        · exact ⟨Sum.inl 1, hadj01, fun h => by
            rcases (uAdj_child_iff j (Sum.inl 1)).mp h with h1 | ⟨_, h1⟩
            · injection h1 with h2; exact absurd h2 (by decide)
            · cases h1⟩
        · exact ⟨Sum.inr (Sum.inl j0), hadj0j0, fun h => by
            rcases (uAdj_child_iff j0 _).mp (G.adj_symm h) with h1 | ⟨_, h1⟩ <;> cases h1⟩
        · exact ⟨Sum.inl 1, hadj01, fun h => by
            have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp h; cases this⟩
    · have hdl0 : 0 < dl 0 := (hdl 0).mpr h0s
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, hdl0⟩⟩)), ⟨by simp, Or.inl rfl⟩, ?_⟩
      intro h
      exact hu ((uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ u).mp (G.adj_symm h))
  refine ⟨gc_lower_bound G root ⟨Sum.inl 1, hadj01⟩ hN_dom h_no_univ h_no_common, ?_⟩
  refine gc_upper_bound_general G root ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hk_or with hk | ⟨h0s, _⟩
    · omega
    · have := (hdl 0).mpr h0s; omega
  · omega
  · intro u hua hnadj
    cases u with
    | inl i =>
      fin_cases i
      · exact (hua rfl).elim
      · exact (hnadj hadj01).elim
      · rw [uDeg_core, uCoreDeg_eq, coreDeg_c4]; simp [hdl2]
      · exact (hnadj hadj03).elim
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact (hnadj ⟨by simp, Or.inl rfl⟩).elim
      · rw [uDeg_dleaf]; omega
      · rw [uDeg_cleaf]; omega
  · intro S hnoa hdom
    let D : Finset (UVertex 4 0 k dl cl_arr) :=
      Finset.univ.image (fun t : Fin (dl 0) =>
        (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 4 0 k dl cl_arr))
    have hD_card : D.card = dl 0 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        injection hab with h1; injection h1 with h2; injection h2 with h3
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
    have hD_sub : D ⊆ S := uDom_root_leaves S hnoa hdom
    let F' : Fin (k + 2) → Finset (UVertex 4 0 k dl cl_arr) := fun r =>
      if h : r.val < k then
        {Sum.inr (Sum.inl ⟨r.val, h⟩),
          Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
      else if r.val = k then
        {Sum.inl 3, d3}
      else
        {Sum.inl 1, Sum.inl 2} ∪
          Finset.univ.image (fun t : Fin (dl 1) =>
            (Sum.inr (Sum.inr (Sum.inl ⟨1, t⟩)) : UVertex 4 0 k dl cl_arr))
    have hle := card_subset_plus_hits S D (k + 2) F' hD_sub
      (by
        intro r
        rw [Finset.disjoint_left]
        intro x hxD hxF
        rw [Finset.mem_image] at hxD
        rcases hxD with ⟨t, _, rfl⟩
        dsimp only [F'] at hxF
        split_ifs at hxF with h1 h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d3] at hxF
          rcases hxF with h | h
          · cases h
          · injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hxF
          rcases hxF with (h | h) | ⟨t', h⟩
          · cases h
          · cases h
          · injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide))
      (by
        intro r1 r2 hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        dsimp only [F'] at hx1 hx2
        split_ifs at hx1 with h1a h1b <;> split_ifs at hx2 with h2a h2b
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · injection h with h1; injection h1 with h2
            exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
        · simp only [Finset.mem_insert, Finset.mem_singleton, d3] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d3] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
        · exact hne (Fin.ext (h1b.trans h2b.symm))
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, d3] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with (h | h) | ⟨_, _, h⟩
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with (h | h) | ⟨_, _, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, d3] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with (h | h) | ⟨_, _, h⟩
          · injection h with h'; exact absurd h' (by decide)
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact absurd (Sigma.mk.inj_iff.mp h3).1 (by decide)
        · exact hne (Fin.ext (by omega)))
      (by
        intro r
        dsimp only [F']
        split_ifs with h1 h2
        · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
        · exact uDom_hits_dleaf S hdom 3 hdl3
        · rcases hdom (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
          · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
          · cases w with
            | inl j =>
              rw [uAdj_core_iff, c4_adj_1] at hadj
              rcases hadj with rfl | rfl
              · exact (hnoa hw).elim
              · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
            | inr r' =>
              rcases r' with j | (leaf | leaf)
              · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                · injection h' with h''; exact absurd h'' (by decide)
                · cases h'
              · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
                injection hl with hl'
                rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
                exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨1, t⟩)), Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
              · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this)
    rw [hD_card] at hle
    omega
  · intro B hnoa hdom
    have h1 : (B ∩ ({Sum.inl 3, d3} : Finset _)).Nonempty := by
      rcases uDom_hits_dleaf (insert root B) hdom 3 hdl3 with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hvB
      · simp [d3, root] at hv
      · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    rcases hk_or with hk | ⟨_, h1s⟩
    · let j0 : Fin k := ⟨0, by omega⟩
      let l0 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
      have h2 : (B ∩ ({Sum.inr (Sum.inl j0), l0} : Finset _)).Nonempty := by
        rcases uDom_hits_child hcl (insert root B) hdom j0 with ⟨v, hv⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hv
        rcases hv.1 with rfl | hvB
        · simp [l0] at hv
        · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
      rcases h1 with ⟨v1, hv1⟩; rcases h2 with ⟨v2, hv2⟩
      rw [Finset.mem_inter] at hv1 hv2
      have hne : v1 ≠ v2 := by
        intro heq; subst heq
        have a1 := hv1.2; have a2 := hv2.2
        simp [d3, l0] at a1 a2
        rcases a1 with rfl | rfl <;> rcases a2 with h | h <;> cases h
      have hsub : ({v1, v2} : Finset _) ⊆ B := by
        intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
    · have hdl1 : 0 < dl 1 := (hdl 1).mpr h1s
      let d1 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨1, ⟨0, hdl1⟩⟩))
      have h2 : (B ∩ ({Sum.inl 1, d1} : Finset _)).Nonempty := by
        rcases uDom_hits_dleaf (insert root B) hdom 1 hdl1 with ⟨v, hv⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hv
        rcases hv.1 with rfl | hvB
        · simp [d1, root] at hv
        · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
      rcases h1 with ⟨v1, hv1⟩; rcases h2 with ⟨v2, hv2⟩
      rw [Finset.mem_inter] at hv1 hv2
      have hne : v1 ≠ v2 := by
        intro heq; subst heq
        have a1 := hv1.2; have a2 := hv2.2
        simp [d3, d1] at a1 a2
        rcases a1 with rfl | rfl <;> rcases a2 with h | h
        · injection h with h'; exact absurd h' (by decide)
        · cases h
        · cases h
        · injection h with h1'; injection h1' with h2'; injection h2' with h3'
          exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
      have hsub : ({v1, v2} : Finset _) ⊆ B := by
        intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
  · intro w haw
    cases w with
    | inl i =>
      rw [uAdj_core_iff, c4_adj_0] at haw
      rw [uDeg_core, uCoreDeg_eq, coreDeg_c4]
      rcases haw with rfl | rfl
      · simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]; omega
      · simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        rcases hk_or with hk | ⟨_, h1s⟩
        · omega
        · have := (hdl 1).mpr h1s; omega
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rw [uDeg_child]
        have := uSum_cl_ge_one k cl_arr hcl j
        omega
      · rw [uDeg_dleaf]; omega
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm haw)
        dsimp only [root] at this; cases this
  · by_cases h0 : 0 < dl 0
    · right
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, h0⟩⟩)), ⟨by simp, Or.inl rfl⟩, ?_⟩
      intro x hx
      exact (uAdj_dleaf_iff ⟨0, ⟨0, h0⟩⟩ x).mp hx
    · left
      have hdl0_zero : dl 0 = 0 := by omega
      rcases hk_or with hk | ⟨h0s, _⟩
      · omega
      · exact absurd ((hdl 0).mpr h0s) h0
  · intro w hwa hdom
    cases w with
    | inl i =>
      fin_cases i
      · exact hwa rfl
      · rcases hdom d3 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ (Sum.inl 1)).mp (G.adj_symm hmem)
          injection this with h1; dsimp only at h1; exact absurd h1 (by decide)
        · have hx3 := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ x).mp hadj
          subst hx3; exact absurd ((uAdj_core_iff _ _).mp hx) (by dsimp only; decide)
      · rcases hk_or with hk | ⟨h0s, _⟩
        · let j0 : Fin k := ⟨0, by omega⟩
          let l0 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
          rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl 2)).mp (G.adj_symm hmem); cases this
          · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
            subst hxj
            rcases (uAdj_child_iff j0 (Sum.inl 2)).mp (G.adj_symm hx) with h1 | ⟨_, h1⟩
            · injection h1 with h2; exact absurd h2 (by decide)
            · cases h1
        · have hdl0 : 0 < dl 0 := (hdl 0).mpr h0s
          let d0 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, hdl0⟩⟩))
          rcases hdom d0 with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ (Sum.inl 2)).mp (G.adj_symm hmem)
            injection this with h1; dsimp only at h1; exact absurd h1 (by decide)
          · have hx0 := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ x).mp hadj
            subst hx0; exact absurd ((uAdj_core_iff _ _).mp hx) (by dsimp only; decide)
      · rcases hk_or with hk | ⟨_, h1s⟩
        · let j0 : Fin k := ⟨0, by omega⟩
          let l0 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
          rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl 3)).mp (G.adj_symm hmem); cases this
          · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
            subst hxj
            rcases (uAdj_child_iff j0 (Sum.inl 3)).mp (G.adj_symm hx) with h1 | ⟨_, h1⟩
            · injection h1 with h2; exact absurd h2 (by decide)
            · cases h1
        · have hdl1 : 0 < dl 1 := (hdl 1).mpr h1s
          let d1 : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨1, ⟨0, hdl1⟩⟩))
          rcases hdom d1 with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_dleaf_iff ⟨1, ⟨0, hdl1⟩⟩ (Sum.inl 3)).mp (G.adj_symm hmem)
            injection this with h1; dsimp only at h1; exact absurd h1 (by decide)
          · have hx1 := (uAdj_dleaf_iff ⟨1, ⟨0, hdl1⟩⟩ x).mp hadj
            subst hx1; exact absurd ((uAdj_core_iff _ _).mp hx) (by dsimp only; decide)
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases hdom (Sum.inl 2) with hmem | ⟨x, hx, hadj⟩
        · rcases (uAdj_child_iff j (Sum.inl 2)).mp hmem with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
        · rcases (uAdj_child_iff j x).mp hx with rfl | ⟨t, rfl⟩
          · rw [uAdj_core_iff] at hadj; exact absurd hadj (by decide)
          · have := (uAdj_cleaf_iff ⟨j, t⟩ (Sum.inl 2)).mp (G.adj_symm hadj); cases this
      · by_cases h3i : leaf.1 = 3
        · rcases hdom (Sum.inl 1) with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp hmem
            injection this with h1; rw [h3i] at h1; exact absurd h1 (by decide)
          · have hxl := (uAdj_dleaf_iff leaf x).mp hx
            subst hxl; rw [h3i, uAdj_core_iff] at hadj; exact absurd hadj (by decide)
        · rcases hdom d3 with hmem | ⟨x, hx, hadj⟩
          · have := (uAdj_dleaf_iff leaf d3).mp hmem; dsimp only [d3] at this; cases this
          · have hx3 := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ x).mp hadj
            subst hx3
            have hxl := (uAdj_dleaf_iff leaf (Sum.inl 3)).mp hx
            injection hxl with h1; exact h3i h1.symm
      · rcases hdom (Sum.inl 2) with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff leaf (Sum.inl 2)).mp hmem; cases this
        · have hxj := (uAdj_cleaf_iff leaf x).mp hx; subst hxj
          rcases (uAdj_child_iff leaf.1 (Sum.inl 2)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
  · intro v0 hav0 hdom
    cases v0 with
    | inl i =>
      rw [uAdj_core_iff, c4_adj_0] at hav0
      rcases hav0 with rfl | rfl
      · rcases hdom (Sum.inl 1) with hmem | ⟨x, hx, hadj⟩
        · exact hmem.2 rfl
        · cases x with
          | inl j =>
            rw [uAdj_core_iff, c4_adj_1] at hadj
            rcases hadj with rfl | rfl
            · exact G.loopless.irrefl _ hx.1
            · have hx1 : G.Adj root (Sum.inl 2) := hx.1
              rw [uAdj_core_iff] at hx1; exact absurd hx1 (by decide)
          | inr r =>
            rcases r with j | (leaf | leaf)
            · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
              · injection h1 with h2; exact absurd h2 (by decide)
              · cases h1
            · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
              have h0 := (uAdj_dleaf_iff leaf root).mp (G.adj_symm hx.1)
              rw [← hl] at h0; dsimp only [root] at h0; injection h0 with h'; exact absurd h' (by decide)
            · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
      · rcases hdom d3 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; injection this with h'; exact absurd h' (by decide)
        · have hx3 := (uAdj_dleaf_iff ⟨3, ⟨0, hdl3⟩⟩ x).mp hadj
          exact hx.2 hx3
    | inr r =>
      rcases r with j | (leaf | leaf)
      · let lj : UVertex 4 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))
        rcases hdom lj with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ x).mp hadj
          exact hx.2 hxj
      · rcases hdom (Sum.inr (Sum.inr (Sum.inl leaf))) with hmem | ⟨x, hx, hadj⟩
        · exact hmem.2 rfl
        · rw [uAdj_dleaf_iff] at hadj; subst hadj
          have h1 := (uAdj_dleaf_iff leaf root).mp (G.adj_symm hav0)
          exact G.loopless.irrefl _ (h1 ▸ hx.1)
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm hav0)
        dsimp only [root] at this; cases this

private lemma family_c3_both (supports : Set (Fin 3))
    (h1 : (1 : Fin 3) ∈ supports) (h2 : (2 : Fin 3) ∈ supports)
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl : ∀ i, 0 < dl i ↔ i ∈ supports) (hcl : ∀ j, 0 < cl_arr j) :
    let G := uGraph 3 0 0 k dl cl_arr
    let root : UVertex 3 0 k dl cl_arr := Sum.inl 0
    let bound := Nat.card (UVertex 3 0 k dl cl_arr) - Nat.card {v // G.Adj root v} + 1
    (∃ blocks, isGCP G blocks ∧ bCount blocks = bound) ∧
      (∀ blocks, isGCP G blocks → bCount blocks ≤ bound) := by
  classical
  intro G root bound
  let j0 : Fin k := ⟨0, by omega⟩
  let l0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
  have hdl1 : 0 < dl 1 := (hdl 1).mpr h1
  have hdl2 : 0 < dl 2 := (hdl 2).mpr h2
  let d1 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨1, ⟨0, hdl1⟩⟩))
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  have hdeg_root : G.degree root = 2 + k + dl 0 := by
    dsimp only [G, root]
    rw [uDeg_core, uCoreDeg_eq, coreDeg_c3]
    simp
  have hcard_V : Fintype.card (UVertex 3 0 k dl cl_arr) =
      3 + k + (∑ i : Fin 3, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 3 0 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl : dl 0 + dl 1 + dl 2 ≤ ∑ i : Fin 3, dl i :=
    uSum_dl_ge_three dl 0 1 2 (by decide) (by decide) (by decide)
  have hadj01 : G.Adj root (Sum.inl 1) := (uAdj_core_iff 0 1).mpr (by decide)
  have hadj02 : G.Adj root (Sum.inl 2) := (uAdj_core_iff 0 2).mpr (by decide)
  have hadj0j0 : G.Adj root (Sum.inr (Sum.inl j0)) := ⟨by simp, Or.inl rfl⟩
  have hN_dom : dom G {x | G.Adj root x} := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact Or.inr ⟨Sum.inl 1, hadj01, hadj01⟩
      · exact Or.inl hadj01
      · exact Or.inl hadj02
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨i, t⟩
        fin_cases i
        · exact Or.inl ⟨by simp, Or.inl rfl⟩
        · exact Or.inr ⟨Sum.inl 1, hadj01, ⟨by simp, Or.inr rfl⟩⟩
        · exact Or.inr ⟨Sum.inl 2, hadj02, ⟨by simp, Or.inr rfl⟩⟩
      · rcases leaf with ⟨j, t⟩
        exact Or.inr ⟨Sum.inr (Sum.inl j), ⟨by simp, Or.inl rfl⟩, ⟨by simp, Or.inr rfl⟩⟩
  have h_no_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj u v := by
    intro v
    cases v with
    | inl i =>
      exact ⟨l0, by simp [l0], fun h => by
        have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp h; cases this⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨d2, by simp [d2], fun h => by
          have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp h; cases this⟩
      · exact ⟨l0, by simp [l0], fun h => by
          have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ _).mp h; cases this⟩
      · exact ⟨d2, by simp [d2], fun h => by
          have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp h; cases this⟩
  have h_no_common : ∀ u, u ≠ root → ∃ x, G.Adj root x ∧ ¬ G.Adj u x := by
    intro u hu
    cases u with
    | inl i =>
      exact ⟨Sum.inr (Sum.inl j0), hadj0j0, fun h => by
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm h) with h1' | ⟨_, h1'⟩
        · exact hu h1'
        · cases h1'⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 1, hadj01, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 1)).mp h with h1' | ⟨_, h1'⟩
          · injection h1' with h2'; exact absurd h2' (by decide)
          · cases h1'⟩
      · exact ⟨Sum.inr (Sum.inl j0), hadj0j0, fun h => by
          rcases (uAdj_child_iff j0 _).mp (G.adj_symm h) with h1' | ⟨_, h1'⟩ <;> cases h1'⟩
      · exact ⟨Sum.inl 1, hadj01, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp h; cases this⟩
  refine ⟨gc_lower_bound G root ⟨Sum.inl 1, hadj01⟩ hN_dom h_no_univ h_no_common, ?_⟩
  refine gc_upper_bound_general G root ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · omega
  · omega
  · intro u hua hnadj
    cases u with
    | inl i =>
      fin_cases i
      · exact (hua rfl).elim
      · exact (hnadj hadj01).elim
      · exact (hnadj hadj02).elim
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact (hnadj ⟨by simp, Or.inl rfl⟩).elim
      · rw [uDeg_dleaf]; omega
      · rw [uDeg_cleaf]; omega
  · intro S hnoa hdom
    let D : Finset (UVertex 3 0 k dl cl_arr) :=
      Finset.univ.image (fun t : Fin (dl 0) =>
        (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
    have hD_card : D.card = dl 0 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        injection hab with h1'; injection h1' with h2'; injection h2' with h3'
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3').2
    have hD_sub : D ⊆ S := uDom_root_leaves S hnoa hdom
    let F' : Fin (k + 2) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
      if h : r.val < k then
        {Sum.inr (Sum.inl ⟨r.val, h⟩),
          Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
      else if r.val = k then
        {Sum.inl 1, d1}
      else
        {Sum.inl 2, d2}
    have hle := card_subset_plus_hits S D (k + 2) F' hD_sub
      (by
        intro r
        rw [Finset.disjoint_left]
        intro x hxD hxF
        rw [Finset.mem_image] at hxD
        rcases hxD with ⟨t, _, rfl⟩
        dsimp only [F'] at hxF
        split_ifs at hxF with h1' h2'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d1] at hxF
          rcases hxF with h | h
          · cases h
          · injection h with h1''; injection h1'' with h2''; injection h2'' with h3''
            exact absurd (Sigma.mk.inj_iff.mp h3'').1 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hxF
          rcases hxF with h | h
          · cases h
          · injection h with h1''; injection h1'' with h2''; injection h2'' with h3''
            exact absurd (Sigma.mk.inj_iff.mp h3'').1 (by decide))
      (by
        intro r1 r2 hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        dsimp only [F'] at hx1 hx2
        split_ifs at hx1 with h1a h1b <;> split_ifs at hx2 with h2a h2b
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · injection h with h1'; injection h1' with h2'
            exact hne (Fin.ext (by simpa using congrArg Fin.val h2'))
          · cases h
          · cases h
          · injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3').1))
        · simp only [Finset.mem_insert, Finset.mem_singleton, d1] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d1] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
        · exact hne (Fin.ext (h1b.trans h2b.symm))
        · simp only [Finset.mem_insert, Finset.mem_singleton, d1, d2] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
        · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, d1, d2] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h
          · injection h with h'; exact absurd h' (by decide)
          · cases h
          · cases h
          · injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
        · exact hne (Fin.ext (by omega)))
      (by
        intro r
        dsimp only [F']
        split_ifs with h1' h2'
        · exact uDom_hits_child hcl S hdom ⟨r.val, h1'⟩
        · exact uDom_hits_dleaf S hdom 1 hdl1
        · exact uDom_hits_dleaf S hdom 2 hdl2)
    rw [hD_card] at hle
    omega
  · intro B hnoa hdom
    have h1' : (B ∩ ({Sum.inr (Sum.inl j0), l0} : Finset _)).Nonempty := by
      rcases uDom_hits_child hcl (insert root B) hdom j0 with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hvB
      · simp [l0] at hv
      · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    have h2' : (B ∩ ({Sum.inl 2, d2} : Finset _)).Nonempty := by
      rcases uDom_hits_dleaf (insert root B) hdom 2 hdl2 with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hvB
      · simp [d2, root] at hv
      · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    rcases h1' with ⟨v1, hv1⟩; rcases h2' with ⟨v2, hv2⟩
    rw [Finset.mem_inter] at hv1 hv2
    have hne : v1 ≠ v2 := by
      intro heq; subst heq
      have a1 := hv1.2; have a2 := hv2.2
      simp [l0, d2] at a1 a2
      rcases a1 with rfl | rfl <;> rcases a2 with h | h <;> cases h
    have hsub : ({v1, v2} : Finset _) ⊆ B := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
  · intro w haw
    cases w with
    | inl i =>
      rw [uAdj_core_iff, c3_adj_0] at haw
      rw [uDeg_core, uCoreDeg_eq, coreDeg_c3]
      rcases haw with rfl | rfl
      · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]; omega
      · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]; omega
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rw [uDeg_child]
        have := uSum_cl_ge_one k cl_arr hcl j
        omega
      · rw [uDeg_dleaf]; omega
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm haw)
        dsimp only [root] at this; cases this
  · by_cases h0 : 0 < dl 0
    · right
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, h0⟩⟩)), ⟨by simp, Or.inl rfl⟩, ?_⟩
      intro x hx
      exact (uAdj_dleaf_iff ⟨0, ⟨0, h0⟩⟩ x).mp hx
    · left
      have hdl0_zero : dl 0 = 0 := by omega
      omega
  · intro w hwa hdom
    cases w with
    | inl i =>
      rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
      · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp (G.adj_symm hmem); cases this
      · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
        subst hxj
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm hx) with h1' | ⟨_, h1'⟩
        · exact hwa h1'
        · cases h1'
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases hdom d2 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp (G.adj_symm hmem); cases this
        · have hx2 := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ x).mp hadj
          subst hx2
          rcases (uAdj_child_iff j (Sum.inl 2)).mp hx with h1' | ⟨_, h1'⟩
          · injection h1' with h2'; exact absurd h2' (by decide)
          · cases h1'
      · rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff leaf l0).mp hmem; dsimp only [l0] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
          subst hxj
          have := (uAdj_dleaf_iff leaf _).mp hx; cases this
      · rcases hdom d2 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff leaf d2).mp hmem; dsimp only [d2] at this; cases this
        · have hxj := (uAdj_cleaf_iff leaf x).mp hx; subst hxj
          have hx2 := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp hadj; cases hx2
  · intro v0 hav0 hdom
    cases v0 with
    | inl i =>
      rw [uAdj_core_iff, c3_adj_0] at hav0
      rcases hav0 with rfl | rfl
      · rcases hdom d1 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨1, ⟨0, hdl1⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; injection this with h'; exact absurd h' (by decide)
        · have hx1 := (uAdj_dleaf_iff ⟨1, ⟨0, hdl1⟩⟩ x).mp hadj
          exact hx.2 hx1
      · rcases hdom d2 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; injection this with h'; exact absurd h' (by decide)
        · have hx2 := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ x).mp hadj
          exact hx.2 hx2
    | inr r =>
      rcases r with j | (leaf | leaf)
      · let lj : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))
        rcases hdom lj with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ x).mp hadj
          exact hx.2 hxj
      · rcases hdom (Sum.inr (Sum.inr (Sum.inl leaf))) with hmem | ⟨x, hx, hadj⟩
        · exact hmem.2 rfl
        · rw [uAdj_dleaf_iff] at hadj; subst hadj
          have h1' := (uAdj_dleaf_iff leaf root).mp (G.adj_symm hav0)
          exact G.loopless.irrefl _ (h1' ▸ hx.1)
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm hav0)
        dsimp only [root] at this; cases this

private lemma family_off_c3 (supports : Set (Fin 4))
    (hsupp_sub : ∀ i ∈ supports, i = 0 ∨ i = 3)
    (k : ℕ) (dl : Fin 4 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hk_or : 2 ≤ k ∨ (3 : Fin 4) ∈ supports)
    (hdl : ∀ i, 0 < dl i ↔ i ∈ supports) (hcl : ∀ j, 0 < cl_arr j) :
    let G := uGraph 3 1 3 k dl cl_arr
    let root : UVertex 3 1 k dl cl_arr := Sum.inl 3
    let bound := Nat.card (UVertex 3 1 k dl cl_arr) - Nat.card {v // G.Adj root v} + 1
    (∃ blocks, isGCP G blocks ∧ bCount blocks = bound) ∧
      (∀ blocks, isGCP G blocks → bCount blocks ≤ bound) := by
  classical
  intro G root bound
  let j0 : Fin k := ⟨0, by omega⟩
  let l0 : UVertex 3 1 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
  have hdl1 : dl 1 = 0 := by
    by_contra h
    have := (hdl 1).mp (Nat.pos_of_ne_zero h)
    rcases hsupp_sub 1 this with h1 | h1 <;> exact absurd h1 (by decide)
  have hdl2 : dl 2 = 0 := by
    by_contra h
    have := (hdl 2).mp (Nat.pos_of_ne_zero h)
    rcases hsupp_sub 2 this with h1 | h1 <;> exact absurd h1 (by decide)
  have hdeg_root : G.degree root = 1 + k + dl 3 := by
    dsimp only [G, root]
    rw [uDeg_core, uCoreDeg_eq, coreDeg_off_c3]
    simp
  have hcard_V : Fintype.card (UVertex 3 1 k dl cl_arr) =
      4 + k + (∑ i : Fin 4, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 3 1 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl03 : dl 0 + dl 3 ≤ ∑ i : Fin 4, dl i := uSum_dl_ge_pair dl 0 3 (by decide)
  have hadj30 : G.Adj root (Sum.inl 0) := (uAdj_core_iff 3 0).mpr (by decide)
  have hadj3j0 : G.Adj root (Sum.inr (Sum.inl j0)) := ⟨by simp, Or.inl rfl⟩
  have hN_dom : dom G {x | G.Adj root x} := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact Or.inl hadj30
      · exact Or.inr ⟨Sum.inl 0, hadj30, (uAdj_core_iff 1 0).mpr (by decide)⟩
      · exact Or.inr ⟨Sum.inl 0, hadj30, (uAdj_core_iff 2 0).mpr (by decide)⟩
      · exact Or.inr ⟨Sum.inl 0, hadj30, hadj30⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨i, t⟩
        have hi : i ∈ supports := (hdl i).mp (Nat.pos_of_ne_zero (Fin.pos t).ne')
        rcases hsupp_sub i hi with rfl | rfl
        · exact Or.inr ⟨Sum.inl 0, hadj30, ⟨by simp, Or.inr rfl⟩⟩
        · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨j, t⟩
        exact Or.inr ⟨Sum.inr (Sum.inl j), ⟨by simp, Or.inl rfl⟩, ⟨by simp, Or.inr rfl⟩⟩
  have h_no_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj u v := by
    intro v
    cases v with
    | inl i =>
      exact ⟨l0, by simp [l0], fun h => by
        have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp h; cases this⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 1, by simp, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1⟩
      · exact ⟨l0, by simp [l0], fun h => by
          have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ _).mp h; cases this⟩
      · exact ⟨Sum.inl 1, by simp, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm h); cases this⟩
  have h_no_common : ∀ u, u ≠ root → ∃ x, G.Adj root x ∧ ¬ G.Adj u x := by
    intro u hu
    cases u with
    | inl i =>
      exact ⟨Sum.inr (Sum.inl j0), hadj3j0, fun h => by
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm h) with h1 | ⟨_, h1⟩
        · exact hu h1
        · cases h1⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨Sum.inl 0, hadj30, fun h => by
          rcases (uAdj_child_iff j (Sum.inl 0)).mp h with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1⟩
      · exact ⟨Sum.inr (Sum.inl j0), hadj3j0, fun h => by
          rcases (uAdj_child_iff j0 _).mp (G.adj_symm h) with h1 | ⟨_, h1⟩ <;> cases h1⟩
      · exact ⟨Sum.inl 0, hadj30, fun h => by
          have := (uAdj_cleaf_iff leaf (Sum.inl 0)).mp h; cases this⟩
  refine ⟨gc_lower_bound G root ⟨Sum.inl 0, hadj30⟩ hN_dom h_no_univ h_no_common, ?_⟩
  refine gc_upper_bound_general G root ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hk_or with hk2 | h3s
    · omega
    · have := (hdl 3).mpr h3s; omega
  · omega
  · intro u hua hnadj
    cases u with
    | inl i =>
      fin_cases i
      · exact (hnadj hadj30).elim
      · rw [uDeg_core, uCoreDeg_eq, coreDeg_off_c3]; simp [hdl1]
      · rw [uDeg_core, uCoreDeg_eq, coreDeg_off_c3]; simp [hdl2]
      · exact (hua rfl).elim
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact (hnadj ⟨by simp, Or.inl rfl⟩).elim
      · rw [uDeg_dleaf]; omega
      · rw [uDeg_cleaf]; omega
  · intro S hnoa hdom
    let D : Finset (UVertex 3 1 k dl cl_arr) :=
      Finset.univ.image (fun t : Fin (dl 3) =>
        (Sum.inr (Sum.inr (Sum.inl ⟨3, t⟩)) : UVertex 3 1 k dl cl_arr))
    have hD_card : D.card = dl 3 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        injection hab with h1; injection h1 with h2; injection h2 with h3
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
    have hD_sub : D ⊆ S := uDom_root_leaves S hnoa hdom
    let F' : Fin (k + 1) → Finset (UVertex 3 1 k dl cl_arr) := fun r =>
      if h : r.val < k then
        {Sum.inr (Sum.inl ⟨r.val, h⟩),
          Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
      else
        {Sum.inl 0, Sum.inl 1, Sum.inl 2}
    have hle := card_subset_plus_hits S D (k + 1) F' hD_sub
      (by
        intro r
        rw [Finset.disjoint_left]
        intro x hxD hxF
        rw [Finset.mem_image] at hxD
        rcases hxD with ⟨t, _, rfl⟩
        dsimp only [F'] at hxF
        split_ifs at hxF with h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with h | h | h <;> cases h)
      (by
        intro r1 r2 hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        dsimp only [F'] at hx1 hx2
        split_ifs at hx1 with h1a <;> split_ifs at hx2 with h2a
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · injection h with h1; injection h1 with h2
            exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h | h <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h | h <;> cases h
        · exact hne (Fin.ext (by omega)))
      (by
        intro r
        dsimp only [F']
        split_ifs with h1
        · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
        · rcases hdom (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
          · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨hmem, by simp⟩⟩
          · cases w with
            | inl j =>
              rw [uAdj_core_iff, offc3_adj_1] at hadj
              rcases hadj with rfl | rfl
              · exact ⟨Sum.inl 0, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
              · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨hw, by simp⟩⟩
            | inr r' =>
              rcases r' with j | (leaf | leaf)
              · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                · injection h' with h''; exact absurd h'' (by decide)
                · cases h'
              · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
                injection hl with hl'; rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
                have := t.isLt; omega
              · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this)
    rw [hD_card] at hle
    omega
  · intro B hnoa hdom
    have h1 : (B ∩ ({Sum.inr (Sum.inl j0), l0} : Finset _)).Nonempty := by
      rcases uDom_hits_child hcl (insert root B) hdom j0 with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hvB
      · simp [l0] at hv
      · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    have h2 : (B ∩ ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset _)).Nonempty := by
      rcases hdom (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with h | h
        · injection h with h'; exact absurd h' (by decide)
        · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hwB
        · rw [uAdj_core_iff] at hadj; exact absurd hadj (by decide)
        · cases w with
          | inl j =>
            rw [uAdj_core_iff, offc3_adj_1] at hadj
            rcases hadj with rfl | rfl
            · exact ⟨Sum.inl 0, Finset.mem_inter.mpr ⟨hwB, by simp⟩⟩
            · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨hwB, by simp⟩⟩
          | inr r' =>
            rcases r' with j | (leaf | leaf)
            · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
              · injection h' with h''; exact absurd h'' (by decide)
              · cases h'
            · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
              injection hl with hl'; rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
              have := t.isLt; omega
            · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
    rcases h1 with ⟨v1, hv1⟩; rcases h2 with ⟨v2, hv2⟩
    rw [Finset.mem_inter] at hv1 hv2
    have hne : v1 ≠ v2 := by
      intro heq; subst heq
      have a1 := hv1.2; have a2 := hv2.2
      simp [l0] at a1 a2
      rcases a1 with rfl | rfl <;> rcases a2 with h | h | h <;> cases h
    have hsub : ({v1, v2} : Finset _) ⊆ B := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
  · intro w haw
    cases w with
    | inl i =>
      rw [uAdj_core_iff, offc3_adj_3] at haw
      subst haw
      rw [uDeg_core, uCoreDeg_eq, coreDeg_off_c3]
      simp only [show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte]; omega
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rw [uDeg_child]
        have := uSum_cl_ge_one k cl_arr hcl j
        omega
      · rw [uDeg_dleaf]; omega
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm haw)
        dsimp only [root] at this; cases this
  · by_cases h3 : 0 < dl 3
    · right
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨3, ⟨0, h3⟩⟩)), ⟨by simp, Or.inl rfl⟩, ?_⟩
      intro x hx
      exact (uAdj_dleaf_iff ⟨3, ⟨0, h3⟩⟩ x).mp hx
    · left
      have hdl3_zero : dl 3 = 0 := by omega
      rcases hk_or with hk2 | h3s
      · omega
      · exact absurd ((hdl 3).mpr h3s) h3
  · intro w hwa hdom
    cases w with
    | inl i =>
      rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
      · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp (G.adj_symm hmem); cases this
      · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
        subst hxj
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm hx) with h1 | ⟨_, h1⟩
        · exact hwa h1
        · cases h1
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases hdom (Sum.inl 1) with hmem | ⟨x, hx, hadj⟩
        · rcases (uAdj_child_iff j (Sum.inl 1)).mp hmem with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
        · rcases (uAdj_child_iff j x).mp hx with rfl | ⟨t, rfl⟩
          · rw [uAdj_core_iff] at hadj; exact absurd hadj (by decide)
          · have := (uAdj_cleaf_iff ⟨j, t⟩ (Sum.inl 1)).mp (G.adj_symm hadj); cases this
      · rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff leaf l0).mp hmem; dsimp only [l0] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
          subst hxj
          have := (uAdj_dleaf_iff leaf _).mp hx; cases this
      · rcases hdom (Sum.inl 1) with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp hmem; cases this
        · have hxj := (uAdj_cleaf_iff leaf x).mp hx; subst hxj
          rcases (uAdj_child_iff leaf.1 (Sum.inl 1)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
  · intro v0 hav0 hdom
    cases v0 with
    | inl i =>
      rw [uAdj_core_iff, offc3_adj_3] at hav0
      subst hav0
      rcases hdom (Sum.inl 1) with hmem | ⟨x, hx, hadj⟩
      · have h1 : G.Adj root (Sum.inl 1) := hmem.1
        rw [uAdj_core_iff] at h1; exact absurd h1 (by decide)
      · cases x with
        | inl j =>
          rw [uAdj_core_iff, offc3_adj_1] at hadj
          rcases hadj with rfl | rfl
          · exact hx.2 rfl
          · have hx1 : G.Adj root (Sum.inl 2) := hx.1
            rw [uAdj_core_iff] at hx1; exact absurd hx1 (by decide)
        | inr r =>
          rcases r with j | (leaf | leaf)
          · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h1 | ⟨_, h1⟩
            · injection h1 with h2; exact absurd h2 (by decide)
            · cases h1
          · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
            injection hl with hl'; rcases leaf with ⟨i', t⟩; dsimp only at hl'; subst hl'
            have := t.isLt; omega
          · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
    | inr r =>
      rcases r with j | (leaf | leaf)
      · let lj : UVertex 3 1 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))
        rcases hdom lj with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ root).mp (G.adj_symm hmem.1)
          dsimp only [root] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j, ⟨0, hcl j⟩⟩ x).mp hadj
          exact hx.2 hxj
      · rcases hdom (Sum.inr (Sum.inr (Sum.inl leaf))) with hmem | ⟨x, hx, hadj⟩
        · exact hmem.2 rfl
        · rw [uAdj_dleaf_iff] at hadj; subst hadj
          have h1 := (uAdj_dleaf_iff leaf root).mp (G.adj_symm hav0)
          exact G.loopless.irrefl _ (h1 ▸ hx.1)
      · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm hav0)
        dsimp only [root] at this; cases this

private lemma c3_02_dom_no_a
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hdl0 : 0 < dl 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex 3 0 k dl cl_arr))
    (hnoa : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ S)
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) (S : Set _)) :
    dl 0 + k + 1 ≤ S.card := by
  classical
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) =>
      (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hD_card : D.card = dl 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  let F' : Fin (k + 1) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
    if h : r.val < k then
      {Sum.inr (Sum.inl ⟨r.val, h⟩),
        Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
    else
      {Sum.inl 2, d2}
  have hle := card_subset_plus_hits S D (k + 1) F' (uDom_root_leaves S hnoa hdom)
    (by
      intro r; rw [Finset.disjoint_left]; intro x hxD hxF
      rcases Finset.mem_image.mp hxD with ⟨t, _, rfl⟩
      dsimp only [F'] at hxF; split_ifs at hxF with h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF; rcases hxF with h | h <;> cases h
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hxF
        rcases hxF with h | h
        · cases h
        · injection h with h1'; injection h1' with h2'; injection h2' with h3'
          exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide))
    (by
      intro r1 r2 hne; rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [F'] at hx1 hx2; split_ifs at hx1 with h1a <;> split_ifs at hx2 with h2a
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · injection h with h1; injection h1 with h2
          exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
        · cases h
        · cases h
        · injection h with h1; injection h1 with h2; injection h2 with h3
          exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
      · exact hne (Fin.ext (by omega)))
    (by
      intro r; dsimp only [F']; split_ifs with h1
      · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
      · exact uDom_hits_dleaf S hdom 2 hdl2)
  rw [hD_card] at hle; omega

private lemma c3_02_dom_no_a_no1
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex 3 0 k dl cl_arr))
    (hnoa : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ S)
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) (S : Set _))
    (h1S : (Sum.inl 1 : UVertex 3 0 k dl cl_arr) ∈ S) :
    dl 0 + k + 2 ≤ S.card := by
  classical
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) =>
      (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hD_card : D.card = dl 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  let F' : Fin (k + 2) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
    if h : r.val < k then
      {Sum.inr (Sum.inl ⟨r.val, h⟩),
        Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
    else if r.val = k then
      {Sum.inl 2, d2}
    else
      {Sum.inl 1}
  have hle := card_subset_plus_hits S D (k + 2) F' (uDom_root_leaves S hnoa hdom)
    (by
      intro r; rw [Finset.disjoint_left]; intro x hxD hxF
      rcases Finset.mem_image.mp hxD with ⟨t, _, rfl⟩
      dsimp only [F'] at hxF; split_ifs at hxF with h1 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF; rcases hxF with h | h <;> cases h
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hxF
        rcases hxF with h | h
        · cases h
        · injection h with h1'; injection h1' with h2'; injection h2' with h3'
          exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
      · simp only [Finset.mem_singleton] at hxF; cases hxF)
    (by
      intro r1 r2 hne; rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [F'] at hx1 hx2; split_ifs at hx1 with h1a h1b <;> split_ifs at hx2 with h2a h2b
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · injection h with h1; injection h1 with h2
          exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
        · cases h
        · cases h
        · injection h with h1; injection h1 with h2; injection h2 with h3
          exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> cases hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;> cases h
      · exact hne (Fin.ext (h1b.trans h2b.symm))
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx1 with rfl | rfl
        · injection hx2 with h'; exact absurd h' (by decide)
        · cases hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx2 with rfl | rfl <;> cases hx1
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx2 with rfl | rfl
        · injection hx1 with h'; exact absurd h' (by decide)
        · cases hx1
      · exact hne (Fin.ext (by omega)))
    (by
      intro r; dsimp only [F']; split_ifs with h1 h2
      · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
      · exact uDom_hits_dleaf S hdom 2 hdl2
      · exact ⟨Sum.inl 1, Finset.mem_inter.mpr ⟨h1S, by simp⟩⟩)
  rw [hD_card] at hle; omega

private lemma c3_02_dom_no_a_has2
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hdl1 : dl 1 = 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex 3 0 k dl cl_arr))
    (hnoa : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ S)
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) (S : Set _))
    (hcard : S.card ≤ dl 0 + k + 1) :
    (Sum.inl 2 : UVertex 3 0 k dl cl_arr) ∈ S := by
  classical
  by_contra h2
  rcases hdom (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
  · exact absurd (c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl S hnoa hdom hmem) (by omega)
  · cases w with
    | inl i =>
      rw [uAdj_core_iff, c3_adj_1] at hadj
      rcases hadj with rfl | rfl
      · exact hnoa hw
      · exact h2 hw
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases (uAdj_child_iff j (Sum.inl 1)).mp ((uGraph 3 0 0 k dl cl_arr).adj_symm hadj) with h' | ⟨_, h'⟩
        · injection h' with h''; exact absurd h'' (by decide)
        · cases h'
      · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp ((uGraph 3 0 0 k dl cl_arr).adj_symm hadj)
        injection hl with hl'; rcases leaf with ⟨i, t⟩; dsimp only at hl'; subst hl'
        exact absurd t.isLt (by omega)
      · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp ((uGraph 3 0 0 k dl cl_arr).adj_symm hadj); cases this

private lemma c3_02_dom_no_a_nod2
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hdl1 : dl 1 = 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex 3 0 k dl cl_arr))
    (hnoa : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ S)
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) (S : Set _))
    (hcard : S.card ≤ dl 0 + k + 1) :
    (Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩)) : UVertex 3 0 k dl cl_arr) ∉ S := by
  classical
  intro hd2S
  have h2S := c3_02_dom_no_a_has2 k dl cl_arr hdl1 hdl2 hcl S hnoa hdom hcard
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) =>
      (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hD_card : D.card = dl 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  let F' : Fin (k + 2) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
    if h : r.val < k then
      {Sum.inr (Sum.inl ⟨r.val, h⟩),
        Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
    else if r.val = k then
      {Sum.inl 2}
    else
      {d2}
  have hle := card_subset_plus_hits S D (k + 2) F' (uDom_root_leaves S hnoa hdom)
    (by
      intro r; rw [Finset.disjoint_left]; intro x hxD hxF
      rcases Finset.mem_image.mp hxD with ⟨t, _, rfl⟩
      dsimp only [F'] at hxF; split_ifs at hxF with h1 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF; rcases hxF with h | h <;> cases h
      · simp only [Finset.mem_singleton] at hxF; cases hxF
      · simp only [Finset.mem_singleton, d2] at hxF
        injection hxF with h1'; injection h1' with h2'; injection h2' with h3'
        exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide))
    (by
      intro r1 r2 hne; rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [F'] at hx1 hx2; split_ifs at hx1 with h1a h1b <;> split_ifs at hx2 with h2a h2b
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · injection h with h1; injection h1 with h2
          exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
        · cases h
        · cases h
        · injection h with h1; injection h1 with h2; injection h2 with h3
          exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> cases hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx1 with rfl | rfl <;> cases hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx2 with rfl | rfl <;> cases hx1
      · exact hne (Fin.ext (h1b.trans h2b.symm))
      · simp only [Finset.mem_singleton, d2] at hx1 hx2; subst hx1; cases hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hx1 hx2
        rcases hx2 with rfl | rfl <;> cases hx1
      · simp only [Finset.mem_singleton, d2] at hx1 hx2; subst hx2; cases hx1
      · exact hne (Fin.ext (by omega)))
    (by
      intro r; dsimp only [F']; split_ifs with h1 h2
      · exact uDom_hits_child hcl S hdom ⟨r.val, h1⟩
      · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨h2S, by simp⟩⟩
      · exact ⟨d2, Finset.mem_inter.mpr ⟨hd2S, by simp⟩⟩)
  rw [hD_card] at hle; omega

private lemma c3_02_dom_with_a_hits
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (B : Finset (UVertex 3 0 k dl cl_arr))
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) ((insert (Sum.inl 0) B : Finset _) : Set _)) :
    (B ∩ ({Sum.inr (Sum.inl ⟨0, hk⟩),
      Sum.inr (Sum.inr (Sum.inr ⟨⟨0, hk⟩, ⟨0, hcl ⟨0, hk⟩⟩⟩))} : Finset _)).Nonempty ∧
    (B ∩ ({Sum.inl 2, Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))} : Finset _)).Nonempty := by
  classical
  constructor
  · rcases uDom_hits_child hcl (insert (Sum.inl 0) B) hdom ⟨0, hk⟩ with ⟨v, hv⟩
    rw [Finset.mem_inter, Finset.mem_insert] at hv
    rcases hv.1 with rfl | hvB
    · simp at hv
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
  · rcases uDom_hits_dleaf (insert (Sum.inl 0) B) hdom 2 hdl2 with ⟨v, hv⟩
    rw [Finset.mem_inter, Finset.mem_insert] at hv
    rcases hv.1 with rfl | hvB
    · simp at hv
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩

private lemma c3_02_dom_with_a
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (B : Finset (UVertex 3 0 k dl cl_arr))
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) ((insert (Sum.inl 0) B : Finset _) : Set _)) :
    2 ≤ B.card := by
  classical
  rcases c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl B hdom with ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
  rw [Finset.mem_inter] at hv1 hv2
  have hne : v1 ≠ v2 := by
    intro heq; subst heq
    have a1 := hv1.2; have a2 := hv2.2
    simp at a1 a2
    rcases a1 with rfl | rfl <;> rcases a2 with h | h <;> cases h
  have hsub : ({v1, v2} : Finset _) ⊆ B := by
    intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv1.1; exact hv2.1
  have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this

private lemma c3_02_gamma3
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl0 : 0 < dl 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (S : Finset (UVertex 3 0 k dl cl_arr))
    (hdom : dom (uGraph 3 0 0 k dl cl_arr) (S : Set _)) :
    3 ≤ S.card := by
  classical
  by_cases ha : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∈ S
  · have hS : insert (Sum.inl 0) (S.erase (Sum.inl 0)) = S := Finset.insert_erase ha
    have h2 := c3_02_dom_with_a k dl cl_arr hk hdl2 hcl (S.erase (Sum.inl 0)) (by rwa [hS])
    have := Finset.card_erase_of_mem ha; omega
  · have := c3_02_dom_no_a k dl cl_arr hdl0 hdl2 hcl S ha hdom; omega

private lemma c3_02_case_eq
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl0 : 0 < dl 0) (hdl1 : dl 1 = 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (P : Finset (Finset (UVertex 3 0 k dl cl_arr)))
    (hP_ne : ∀ X ∈ P, X.Nonempty)
    (hP_disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y)
    (hP_cover : ∀ v, ∃ X ∈ P, v ∈ X)
    (hP_partner : ∀ X ∈ P, ∃ Y ∈ P, Y ≠ X ∧ ¬ gdom (uGraph 3 0 0 k dl cl_arr) (X : Set _) ∧
      gdom (uGraph 3 0 0 k dl cl_arr) ((X ∪ Y : Finset _) : Set _))
    (hP_not_dom : ∀ X ∈ P, ¬ dom (uGraph 3 0 0 k dl cl_arr) (X : Set _))
    (hdef_le : P.sum (fun Z => Z.card - 1) ≤ (2 + k + dl 0) - 2)
    (X Y : Finset (UVertex 3 0 k dl cl_arr))
    (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y)
    (haX : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ X)
    (haY : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ Y)
    (hsumXY : X.card + Y.card = 2 + k + dl 0)
    (hdomXY : dom (uGraph 3 0 0 k dl cl_arr) ((X ∪ Y : Finset _) : Set _))
    (hdomRX : dom (uGraph 3 0 0 k dl cl_arr) ((insert (Sum.inl 0) X : Finset _) : Set _)) :
    False := by
  classical
  let G := uGraph 3 0 0 k dl cl_arr
  let root : UVertex 3 0 k dl cl_arr := Sum.inl 0
  let j0 : Fin k := ⟨0, hk⟩
  let l0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
  let d0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, hdl0⟩⟩))
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) => (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hD_card : D.card = dl 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  have hcard_V : Fintype.card (UVertex 3 0 k dl cl_arr) =
      3 + k + (∑ i : Fin 3, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 3 0 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl : ∑ i : Fin 3, dl i = dl 0 + dl 2 := by rw [Fin.sum_univ_three, hdl1]; omega
  have hdisjXY : Disjoint X Y := hP_disj X hX Y hY hXY
  have hXpos := (hP_ne X hX).card_pos
  have hYpos := (hP_ne Y hY).card_pos
  have hdefXY : (X.card - 1) + (Y.card - 1) = P.sum (fun Z => Z.card - 1) := by
    have := two_blocks_card_le P X Y hX hY hXY; omega
  have hsing : ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Z.card = 1 :=
    eq_deficit_implies_other_singleton P hP_ne X Y hX hY hXY hdefXY
  have hsing_mem : ∀ v : UVertex 3 0 k dl cl_arr, v ∉ X → v ∉ Y → ({v} : Finset _) ∈ P := by
    intro v hvX hvY
    rcases hP_cover v with ⟨Z, hZ, hvZ⟩
    have hZeq : Z = {v} := Finset.card_eq_one.mp (hsing Z hZ (fun h => hvX (h ▸ hvZ)) (fun h => hvY (h ▸ hvZ)))
      |>.elim fun z hz => by rw [hz] at hvZ; simp at hvZ; subst hvZ; exact hz
    rwa [← hZeq]
  have hX_ge2 : 2 ≤ X.card := c3_02_dom_with_a k dl cl_arr hk hdl2 hcl X hdomRX
  by_cases hX2 : X.card = 2
  · rcases c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl X hdomRX with ⟨⟨p0, hp0⟩, ⟨q2, hq2⟩⟩
    rw [Finset.mem_inter] at hp0 hq2
    have hpq_ne : p0 ≠ q2 := by
      intro heq; subst heq
      have a1 := hp0.2; have a2 := hq2.2; simp at a1 a2
      rcases a1 with rfl | rfl <;> rcases a2 with h | h <;> cases h
    have hX_eq : X = {p0, q2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp at hz; rcases hz with rfl | rfl; exact hp0.1; exact hq2.1
      · rw [Finset.card_pair hpq_ne, hX2]
    have h1notX : Sum.inl 1 ∉ X := by
      rw [hX_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have a1 := hp0.2; rw [← h] at a1; simp at a1
      · have a2 := hq2.2; rw [← h] at a2; simp at a2
    have hd0notX : d0 ∉ X := by
      rw [hX_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have a1 := hp0.2; rw [← h] at a1; simp [d0] at a1
      · have a2 := hq2.2; rw [← h] at a2; simp [d0] at a2
    have hno_pair_X : ∀ v : UVertex 3 0 k dl cl_arr, v ≠ root → v ≠ d0 → ¬ dom G ((insert v X : Finset _) : Set _) := by
      intro v hvr hvd0 hdomvX
      rcases hdomvX d0 with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with h | h
        · exact hvd0 h.symm
        · exact hd0notX h
      · have hwr := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ w).mp hadj
        rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hwX
        · exact hvr hwr
        · exact haX (hwr ▸ hwX)
    by_cases h1Y : Sum.inl 1 ∈ Y
    · have hDsubXY : D ⊆ X ∪ Y := uDom_root_leaves (X ∪ Y) (by rw [Finset.mem_union]; tauto) hdomXY
      have hDsubY : D ⊆ Y := by
        intro z hz
        rcases Finset.mem_union.mp (hDsubXY hz) with hzX | hzY
        · exfalso; rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
          rw [hX_eq] at hzX; simp only [Finset.mem_insert, Finset.mem_singleton] at hzX
          rcases hzX with h | h
          · have a1 := hp0.2; rw [← h] at a1; simp at a1
          · have a2 := hq2.2; rw [← h] at a2; simp at a2
        · exact hzY
      have h1notD : Sum.inl 1 ∉ D := fun h => by rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
      have hk1 : k = 1 := by
        let Fk1 : Fin (k + 1) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
          if h : r.val < k then
            {Sum.inr (Sum.inl ⟨r.val, h⟩),
              Sum.inr (Sum.inr (Sum.inr ⟨⟨r.val, h⟩, ⟨0, hcl ⟨r.val, h⟩⟩⟩))}
          else {Sum.inl 2, d2}
        have hle := card_subset_plus_hits X ∅ (k + 1) Fk1 (Finset.empty_subset _)
          (fun _ => Finset.disjoint_empty_left _)
          (by
            intro r1 r2 hne; rw [Finset.disjoint_left]; intro z hz1 hz2
            dsimp only [Fk1] at hz1 hz2; split_ifs at hz1 with h1a <;> split_ifs at hz2 with h2a
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
              · injection h with h1; injection h1 with h2
                exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
              · cases h
              · cases h
              · injection h with h1; injection h1 with h2; injection h2 with h3
                exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
            · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> cases h
            · simp only [Finset.mem_insert, Finset.mem_singleton, d2] at hz1 hz2
              rcases hz2 with rfl | rfl <;> rcases hz1 with h | h <;> cases h
            · exact hne (Fin.ext (by omega)))
          (by
            intro r; dsimp only [Fk1]; split_ifs with h1
            · rcases uDom_hits_child hcl (insert root X) hdomRX ⟨r.val, h1⟩ with ⟨z, hz⟩
              rw [Finset.mem_inter, Finset.mem_insert] at hz
              rcases hz.1 with rfl | hzX
              · simp [root] at hz
              · exact ⟨z, Finset.mem_inter.mpr ⟨hzX, hz.2⟩⟩
            · rcases uDom_hits_dleaf (insert root X) hdomRX 2 hdl2 with ⟨z, hz⟩
              rw [Finset.mem_inter, Finset.mem_insert] at hz
              rcases hz.1 with rfl | hzX
              · simp [d2, root] at hz
              · exact ⟨z, Finset.mem_inter.mpr ⟨hzX, hz.2⟩⟩)
        simp at hle; omega
      have hYeq : insert (Sum.inl 1) D = Y := by
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset h1Y hDsubY) ?_
        rw [Finset.card_insert_of_notMem h1notD, hD_card]; omega
      have hexv : ∃ v : UVertex 3 0 k dl cl_arr, (v = Sum.inl 2 ∨ v = d2) ∧ v ≠ q2 := by
        by_cases h : q2 = Sum.inl 2
        · exact ⟨d2, Or.inr rfl, fun heq => by rw [h] at heq; dsimp only [d2] at heq; cases heq⟩
        · exact ⟨Sum.inl 2, Or.inl rfl, fun heq => h heq.symm⟩
      rcases hexv with ⟨v, hv2, hvq2⟩
      have hvX : v ∉ X := by
        rw [hX_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · have a1 := hp0.2; rcases hv2 with rfl | rfl <;> simp [d2] at a1
        · exact hvq2 rfl
      have hvY : v ∉ Y := by
        rw [← hYeq, Finset.mem_insert]; rintro (rfl | hvD)
        · rcases hv2 with h | h
          · injection h with h'; exact absurd h' (by decide)
          · dsimp only [d2] at h; cases h
        · rcases Finset.mem_image.mp hvD with ⟨t, _, ht⟩
          rcases hv2 with rfl | rfl
          · cases ht
          · injection ht with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
      rcases hP_partner {v} (hsing_mem v hvX hvY) with ⟨Q, hQ, _, _, hgdQ⟩
      by_cases hQX : Q = X
      · subst Q
        have hvr : v ≠ root := by rcases hv2 with rfl | rfl <;> simp [root, d2]
        have hvd0 : v ≠ d0 := by
          rcases hv2 with rfl | rfl
          · simp [d0]
          · intro h; injection h with h1'; injection h1' with h2'; injection h2' with h3'
            exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
        exact hno_pair_X v hvr hvd0 (by simpa [Finset.singleton_union] using hgdQ.1)
      · by_cases hQY : Q = Y
        · subst Q
          have hdom' : dom G ((insert v Y : Finset _) : Set _) := by
            simpa [Finset.singleton_union] using hgdQ.1
          rcases uDom_hits_child hcl (insert v Y) hdom' j0 with ⟨z, hz⟩
          rw [Finset.mem_inter, Finset.mem_insert, ← hYeq, Finset.mem_insert] at hz
          rcases hz.1 with rfl | (rfl | hzD)
          · rcases hv2 with rfl | rfl <;> simp [d2] at hz
          · simp at hz
          · rcases Finset.mem_image.mp hzD with ⟨t, _, rfl⟩; simp at hz
        · have hQc := hsing Q hQ hQX hQY
          have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl ({v} ∪ Q) hgdQ.1
          have hle := Finset.card_union_le ({v} : Finset _) Q
          rw [Finset.card_singleton, hQc] at hle; omega
    · rcases hP_partner {Sum.inl 1} (hsing_mem (Sum.inl 1) h1notX h1Y) with ⟨Q, hQ, _, _, hgdQ⟩
      by_cases hQX : Q = X
      · subst Q
        exact hno_pair_X (Sum.inl 1) (by simp [root]) (by simp [d0]) (by simpa [Finset.singleton_union] using hgdQ.1)
      · by_cases hQY : Q = Y
        · subst Q
          have hdom' : dom G ((insert (Sum.inl 1) Y : Finset _) : Set _) := by
            simpa [Finset.singleton_union] using hgdQ.1
          have ha_not : root ∉ insert (Sum.inl 1) Y := by
            rw [Finset.mem_insert]; push Not; exact ⟨by simp [root], haY⟩
          have hge := c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl (insert (Sum.inl 1) Y) ha_not hdom' (Finset.mem_insert_self _ _)
          have hle := Finset.card_insert_le (Sum.inl 1) Y; omega
        · have hQc := hsing Q hQ hQX hQY
          have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl ({Sum.inl 1} ∪ Q) hgdQ.1
          have hle := Finset.card_union_le ({Sum.inl 1} : Finset _) Q
          rw [Finset.card_singleton, hQc] at hle; omega
  · have hX_ge3 : 3 ≤ X.card := by omega
    have hall_v : ∀ v : UVertex 3 0 k dl cl_arr, v ∉ X → v ∉ Y → dom G ((insert v X : Finset _) : Set _) := by
      intro v hvX hvY
      by_cases hvr : v = root
      · subst hvr; exact hdomRX
      · rcases hP_partner {v} (hsing_mem v hvX hvY) with ⟨Q, hQ, _, _, hgdQ⟩
        by_cases hQX : Q = X
        · subst Q; simpa [Finset.singleton_union] using hgdQ.1
        · by_cases hQY : Q = Y
          · subst Q
            have ha_not : root ∉ ({v} : Finset _) ∪ Y := by
              rw [Finset.mem_union, Finset.mem_singleton]; push Not; exact ⟨Ne.symm hvr, haY⟩
            have hge := c3_02_dom_no_a k dl cl_arr hdl0 hdl2 hcl ({v} ∪ Y) ha_not hgdQ.1
            have hle := Finset.card_union_le ({v} : Finset _) Y
            rw [Finset.card_singleton] at hle; omega
          · have hQc := hsing Q hQ hQX hQY
            have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl ({v} ∪ Q) hgdQ.1
            have hle := Finset.card_union_le ({v} : Finset _) Q
            rw [Finset.card_singleton, hQc] at hle; omega
    have hX_ndom := hP_not_dom X hX
    unfold dom at hX_ndom; push Not at hX_ndom
    rcases hX_ndom with ⟨x, hxX, hx_nadj⟩
    have hx_close : x = root ∨ G.Adj root x := by
      rcases hdomRX x with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with rfl | h
        · exact Or.inl rfl
        · exact (hxX h).elim
      · rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hwX
        · exact Or.inr (G.adj_symm hadj)
        · exact (hx_nadj w hwX hadj).elim
    have hrem_card : (Finset.univ \ (X ∪ Y)).card = Fintype.card (UVertex 3 0 k dl cl_arr) - (2 + k + dl 0) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_union_of_disjoint hdisjXY, hsumXY]
    have hsub_Nx : ∀ z : UVertex 3 0 k dl cl_arr, z ∉ X → (∀ w ∈ X, ¬ G.Adj z w) →
        Finset.univ \ (X ∪ Y) ⊆ insert z (G.neighborFinset z) := by
      intro z hzX hz_nadj v hv
      rw [Finset.mem_sdiff, Finset.mem_union] at hv
      rcases hall_v v (fun h => hv.2 (Or.inl h)) (fun h => hv.2 (Or.inr h)) z with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with rfl | h
        · exact Finset.mem_insert_self _ _
        · exact (hzX h).elim
      · rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hwX
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset z _).mpr hadj)
        · exact (hz_nadj w hwX hadj).elim
    rcases hx_close with rfl | hrx
    · have hd0X : d0 ∉ X := fun h => hx_nadj d0 h ⟨by simp [d0], Or.inl rfl⟩
      have hd0_nadj : ∀ w ∈ X, ¬ G.Adj d0 w := fun w hw hadj => by
        have hwr := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ w).mp hadj
        dsimp only at hwr; dsimp only [root] at hxX; exact hxX (hwr ▸ hw)
      have hle := Finset.card_le_card (hsub_Nx d0 hd0X hd0_nadj)
      have hle2 := Finset.card_insert_le d0 (G.neighborFinset d0)
      rw [hrem_card] at hle; rw [SimpleGraph.card_neighborFinset_eq_degree, uDeg_dleaf] at hle2; omega
    · cases x with
      | inl i =>
        rw [uAdj_core_iff, c3_adj_0] at hrx
        rcases hrx with rfl | rfl
        · have hN1_sub : insert (Sum.inl 1) (G.neighborFinset (Sum.inl 1)) ⊆
              ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (UVertex 3 0 k dl cl_arr)) := by
            intro v hv
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
            rcases hv with rfl | hadj
            · simp
            · cases v with
              | inl j => rw [uAdj_core_iff, c3_adj_1] at hadj; rcases hadj with rfl | rfl <;> simp
              | inr r =>
                rcases r with j | (leaf | leaf)
                · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                  · injection h' with h''; exact absurd h'' (by decide)
                  · cases h'
                · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
                  injection hl with hl'; rcases leaf with ⟨i', t⟩; dsimp only at hl'; subst hl'
                  exact absurd t.isLt (by omega)
                · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
          have hsub3 : Finset.univ \ (X ∪ Y) ⊆ ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset _) :=
            (hsub_Nx (Sum.inl 1) hxX hx_nadj).trans hN1_sub
          have hcard3 : ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (UVertex 3 0 k dl cl_arr)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
          have heq3 : Finset.univ \ (X ∪ Y) = {Sum.inl 0, Sum.inl 1, Sum.inl 2} :=
            Finset.eq_of_subset_of_card_le hsub3 (by rw [hrem_card, hcard3]; omega)
          have hnot1 : Sum.inl 1 ∉ X ∪ Y := (Finset.mem_sdiff.mp (by rw [heq3]; simp)).2
          have hnot2 : Sum.inl 2 ∉ X ∪ Y := (Finset.mem_sdiff.mp (by rw [heq3]; simp)).2
          rcases hdomXY (Sum.inl 1) with hmem | ⟨w, hw, hadj⟩
          · exact hnot1 hmem
          · cases w with
            | inl j =>
              rw [uAdj_core_iff, c3_adj_1] at hadj
              rcases hadj with rfl | rfl
              · rw [Finset.mem_coe, Finset.mem_union] at hw; exact hw.elim haX haY
              · exact hnot2 hw
            | inr r =>
              rcases r with j | (leaf | leaf)
              · rcases (uAdj_child_iff j (Sum.inl 1)).mp (G.adj_symm hadj) with h' | ⟨_, h'⟩
                · injection h' with h''; exact absurd h'' (by decide)
                · cases h'
              · have hl := (uAdj_dleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj)
                injection hl with hl'; rcases leaf with ⟨i', t⟩; dsimp only at hl'; subst hl'
                exact absurd t.isLt (by omega)
              · have := (uAdj_cleaf_iff leaf (Sum.inl 1)).mp (G.adj_symm hadj); cases this
        · rcases uDom_hits_dleaf (insert root X) hdomRX 2 hdl2 with ⟨w, hw⟩
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw.1 with rfl | hwX
          · dsimp only [root] at hw; rcases hw.2 with h | h
            · injection h with h'; exact absurd h' (by decide)
            · cases h
          · rcases hw.2 with rfl | rfl
            · exact hxX hwX
            · exact hx_nadj d2 hwX ⟨by simp [d2], Or.inl rfl⟩
      | inr r =>
        rcases r with j | (leaf | leaf)
        · rcases uDom_hits_child hcl (insert root X) hdomRX j with ⟨w, hw⟩
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw.1 with rfl | hwX
          · dsimp only [root] at hw; rcases hw.2 with h | h <;> cases h
          · rcases hw.2 with rfl | rfl
            · exact hxX hwX
            · exact hx_nadj _ hwX ⟨by simp, Or.inl rfl⟩
        · let u : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl leaf))
          have hle := Finset.card_le_card (hsub_Nx u hxX hx_nadj)
          have hle2 := Finset.card_insert_le u (G.neighborFinset u)
          rw [hrem_card] at hle; rw [SimpleGraph.card_neighborFinset_eq_degree, uDeg_dleaf] at hle2; omega
        · have := (uAdj_cleaf_iff leaf root).mp (G.adj_symm hrx)
          dsimp only [root] at this; cases this

private lemma c3_02_case_d1_C1_pair
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl0 : 0 < dl 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (P : Finset (Finset (UVertex 3 0 k dl cl_arr)))
    (hP_ne : ∀ X ∈ P, X.Nonempty)
    (hP_disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y)
    (hP_partner : ∀ X ∈ P, ∃ Y ∈ P, Y ≠ X ∧ ¬ gdom (uGraph 3 0 0 k dl cl_arr) (X : Set _) ∧
      gdom (uGraph 3 0 0 k dl cl_arr) ((X ∪ Y : Finset _) : Set _))
    (X Y C1 R : Finset (UVertex 3 0 k dl cl_arr))
    (hX : X ∈ P) (hY : Y ∈ P) (hC1 : C1 ∈ P) (hR : R ∈ P)
    (hXY : X ≠ Y) (hXC1 : X ≠ C1)
    (hsing3 : ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Z ≠ C1 → Z.card = 1)
    (haX : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ X)
    (hC1eq : C1 = {Sum.inl 1, Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))})
    (hReq : R = {Sum.inl 0})
    (hsumXY : X.card + Y.card = 1 + k + dl 0)
    (hdomXC1 : dom (uGraph 3 0 0 k dl cl_arr) ((X ∪ C1 : Finset _) : Set _)) :
    False := by
  classical
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) => (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hD_card : D.card = dl 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  have haC1 : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ C1 := by rw [hC1eq]; simp
  have hDsubX : D ⊆ X := by
    have hDsubXC1 := uDom_root_leaves (X ∪ C1) (by rw [Finset.mem_union]; tauto) hdomXC1
    intro z hz
    rcases Finset.mem_union.mp (hDsubXC1 hz) with hzX | hzC1
    · exact hzX
    · exfalso; rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
      rw [hC1eq] at hzC1; simp only [Finset.mem_insert, Finset.mem_singleton] at hzC1
      rcases hzC1 with h | h
      · cases h
      · injection h with h1'; injection h1' with h2'; injection h2' with h3'
        exact absurd (Sigma.mk.inj_iff.mp h3').1 (by decide)
  have hXhits : ∀ j : Fin k, (X ∩ ({Sum.inr (Sum.inl j),
      Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))} : Finset _)).Nonempty := by
    intro j
    rcases uDom_hits_child hcl (X ∪ C1) hdomXC1 j with ⟨z, hz⟩
    rw [Finset.mem_inter, Finset.mem_union] at hz
    rcases hz.1 with hzX | hzC1
    · exact ⟨z, Finset.mem_inter.mpr ⟨hzX, hz.2⟩⟩
    · exfalso; rw [hC1eq] at hzC1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzC1
      rcases hzC1 with rfl | rfl <;> simp at hz
  let Fk : Fin k → Finset (UVertex 3 0 k dl cl_arr) := fun j =>
    {Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr ⟨j, ⟨0, hcl j⟩⟩))}
  have hXge : dl 0 + k ≤ X.card := by
    have hle := card_subset_plus_hits X D k Fk hDsubX
      (by
        intro j; rw [Finset.disjoint_left]; intro z hzD hzF
        rcases Finset.mem_image.mp hzD with ⟨t, _, rfl⟩
        simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with h | h <;> cases h)
      (by
        intro j1 j2 hne; rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · injection h with h1; injection h1 with h2; exact hne h2
        · cases h
        · cases h
        · injection h with h1; injection h1 with h2; injection h2 with h3
          exact hne (Sigma.mk.inj_iff.mp h3).1)
      hXhits
    rw [hD_card] at hle; exact hle
  have hYpos := (hP_ne Y hY).card_pos
  have hXeq_card : X.card = dl 0 + k := by omega
  have hYeq_card : Y.card = 1 := by omega
  have h2notX : (Sum.inl 2 : UVertex 3 0 k dl cl_arr) ∉ X := by
    intro h2X
    let Fk1 : Fin (k + 1) → Finset (UVertex 3 0 k dl cl_arr) := fun r =>
      if h : r.val < k then Fk ⟨r.val, h⟩ else {Sum.inl 2}
    have hle := card_subset_plus_hits X D (k + 1) Fk1 hDsubX
      (by
        intro r; rw [Finset.disjoint_left]; intro z hzD hzF
        rcases Finset.mem_image.mp hzD with ⟨t, _, rfl⟩
        dsimp only [Fk1] at hzF; split_ifs at hzF with h1
        · simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hzF; rcases hzF with h | h <;> cases h
        · simp only [Finset.mem_singleton] at hzF; cases hzF)
      (by
        intro r1 r2 hne; rw [Finset.disjoint_left]; intro z hz1 hz2
        dsimp only [Fk1] at hz1 hz2; split_ifs at hz1 with h1a <;> split_ifs at hz2 with h2a
        · simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
          · injection h with h1; injection h1 with h2
            exact hne (Fin.ext (by simpa using congrArg Fin.val h2))
          · cases h
          · cases h
          · injection h with h1; injection h1 with h2; injection h2 with h3
            exact hne (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.mp h3).1))
        · simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> cases hz2
        · simp only [Fk, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz2 with rfl | rfl <;> cases hz1
        · exact hne (Fin.ext (by omega)))
      (by
        intro r; dsimp only [Fk1]; split_ifs with h1
        · exact hXhits ⟨r.val, h1⟩
        · exact ⟨Sum.inl 2, Finset.mem_inter.mpr ⟨h2X, by simp⟩⟩)
    rw [hD_card] at hle; omega
  have hd2notX : d2 ∉ X := fun h =>
    Finset.disjoint_left.mp (hP_disj X hX C1 hC1 hXC1) h (by rw [hC1eq]; simp [d2])
  rcases hP_partner R hR with ⟨Q0, hQ0, _, _, hgdQ0⟩
  have hdomQ0 : dom (uGraph 3 0 0 k dl cl_arr) ((insert (Sum.inl 0) Q0 : Finset _) : Set _) := by
    simpa [hReq, Finset.singleton_union] using hgdQ0.1
  by_cases hQ0X : Q0 = X
  · subst Q0
    rcases (c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl X hdomQ0).2 with ⟨z, hz⟩
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.2 with rfl | rfl
    · exact h2notX hz.1
    · exact hd2notX hz.1
  · by_cases hQ0Y : Q0 = Y
    · subst Q0; have := c3_02_dom_with_a k dl cl_arr hk hdl2 hcl Y hdomQ0; omega
    · by_cases hQ0C1 : Q0 = C1
      · subst Q0
        rcases (c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl C1 hdomQ0).1 with ⟨z, hz⟩
        rw [Finset.mem_inter, hC1eq, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl <;> simp at hz
      · have hQ0c := hsing3 Q0 hQ0 hQ0X hQ0Y hQ0C1
        have := c3_02_dom_with_a k dl cl_arr hk hdl2 hcl Q0 hdomQ0; omega


private lemma c3_02_case_d1
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl0 : 0 < dl 0) (hdl1 : dl 1 = 0) (hdl2 : 0 < dl 2) (hcl : ∀ j, 0 < cl_arr j)
    (P : Finset (Finset (UVertex 3 0 k dl cl_arr)))
    (hP_ne : ∀ X ∈ P, X.Nonempty)
    (hP_disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y)
    (hP_cover : ∀ v, ∃ X ∈ P, v ∈ X)
    (hP_partner : ∀ X ∈ P, ∃ Y ∈ P, Y ≠ X ∧ ¬ gdom (uGraph 3 0 0 k dl cl_arr) (X : Set _) ∧
      gdom (uGraph 3 0 0 k dl cl_arr) ((X ∪ Y : Finset _) : Set _))
    (hdef_le : P.sum (fun Z => Z.card - 1) ≤ (2 + k + dl 0) - 2)
    (A B R : Finset (UVertex 3 0 k dl cl_arr))
    (hA : A ∈ P) (hB : B ∈ P) (hR : R ∈ P)
    (hAR : A ≠ R) (hBR : B ≠ R) (hAB : A ≠ B)
    (haR : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∈ R)
    (ha_notA : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ A)
    (ha_notB : (Sum.inl 0 : UVertex 3 0 k dl cl_arr) ∉ B)
    (hsum_d1 : A.card + B.card = (2 + k + dl 0) - 1)
    (hgdAB : gdom (uGraph 3 0 0 k dl cl_arr) ((A ∪ B : Finset _) : Set _)) :
    False := by
  classical
  let G := uGraph 3 0 0 k dl cl_arr
  let root : UVertex 3 0 k dl cl_arr := Sum.inl 0
  let d0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, hdl0⟩⟩))
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  set d := 2 + k + dl 0
  have hdisjAB : Disjoint A B := hP_disj A hA B hB hAB
  have ha_notAB : root ∉ A ∪ B := by rw [Finset.mem_union]; tauto
  have hApos := (hP_ne A hA).card_pos
  have hBpos := (hP_ne B hB).card_pos
  have hAB_card_eq : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
  have h1notAB : Sum.inl 1 ∉ A ∪ B := fun h1 =>
    absurd (c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl (A ∪ B) ha_notAB hgdAB.1 h1) (by omega)
  have hd2notAB : d2 ∉ A ∪ B := c3_02_dom_no_a_nod2 k dl cl_arr hdl1 hdl2 hcl (A ∪ B) ha_notAB hgdAB.1 (by omega)
  let D : Finset (UVertex 3 0 k dl cl_arr) :=
    Finset.univ.image (fun t : Fin (dl 0) => (Sum.inr (Sum.inr (Sum.inl ⟨0, t⟩)) : UVertex 3 0 k dl cl_arr))
  have hDsubAB : D ⊆ A ∪ B := uDom_root_leaves (A ∪ B) ha_notAB hgdAB.1
  have hrest_le : ∀ Z ∈ P, Z ≠ A → Z ≠ B → Z.card ≤ 2 := by
    intro Z hZ hZA hZB
    have hsub : ({A, B, Z} : Finset (Finset _)) ⊆ P := by
      intro W hW; simp at hW; rcases hW with rfl | rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun W : Finset _ => W.card - 1) hsub
    rw [Finset.sum_insert (by simp [hAB, hZA.symm]), Finset.sum_pair hZB.symm] at hle; omega
  rcases hP_cover (Sum.inl 1) with ⟨C1, hC1, h1C1⟩
  have hC1A : C1 ≠ A := fun h => h1notAB (Finset.mem_union_left B (h ▸ h1C1))
  have hC1B : C1 ≠ B := fun h => h1notAB (Finset.mem_union_right A (h ▸ h1C1))
  have hC1le2 := hrest_le C1 hC1 hC1A hC1B
  have hC1pos := (hP_ne C1 hC1).card_pos
  by_cases hC1_1 : C1.card = 1
  · have hC1eq : C1 = {Sum.inl 1} := Finset.card_eq_one.mp hC1_1 |>.elim fun z hz => by
      rw [hz] at h1C1; simp at h1C1; subst h1C1; exact hz
    rcases hP_partner C1 hC1 with ⟨Q, hQ, _, _, hgdQ⟩
    by_cases hQA : Q = A
    · subst Q
      have ha_not : root ∉ C1 ∪ A := by
        rw [Finset.mem_union, hC1eq, Finset.mem_singleton]; push Not; exact ⟨by simp [root], ha_notA⟩
      have hge := c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl (C1 ∪ A) ha_not hgdQ.1 (Finset.mem_union_left A h1C1)
      have hle := Finset.card_union_le C1 A; omega
    · by_cases hQB : Q = B
      · subst Q
        have ha_not : root ∉ C1 ∪ B := by
          rw [Finset.mem_union, hC1eq, Finset.mem_singleton]; push Not; exact ⟨by simp [root], ha_notB⟩
        have hge := c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl (C1 ∪ B) ha_not hgdQ.1 (Finset.mem_union_left B h1C1)
        have hle := Finset.card_union_le C1 B; omega
      · have hQle2 := hrest_le Q hQ hQA hQB
        by_cases haQ : root ∈ Q
        · have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl (C1 ∪ Q) hgdQ.1
          have hle := Finset.card_union_le C1 Q
          have hQc : Q.card = 2 := by omega
          rcases Finset.card_eq_two.mp hQc with ⟨x, y, _, hQxy⟩
          have hQeq : ∃ w, Q = {root, w} := by
            rw [hQxy] at haQ; simp at haQ
            rcases haQ with rfl | rfl
            · exact ⟨y, hQxy⟩
            · exact ⟨x, by rw [hQxy, Finset.pair_comm]⟩
          rcases hQeq with ⟨w, hQw⟩
          have hdom' : dom G ((insert root ({Sum.inl 1, w} : Finset _) : Finset _) : Set _) := by
            have heq : C1 ∪ Q = insert root {Sum.inl 1, w} := by rw [hC1eq, hQw]; ext z; simp [or_comm, or_left_comm]
            rw [← heq]; exact hgdQ.1
          rcases c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl {Sum.inl 1, w} hdom' with ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
          have hv1w : v1 = w := by
            rcases hv1.1 with rfl | rfl
            · simp at hv1
            · rfl
          have hv2w : v2 = w := by
            rcases hv2.1 with rfl | rfl
            · simp at hv2
            · rfl
          subst hv1w; subst hv2w
          have a1 := hv1.2; have a2 := hv2.2; simp at a1 a2
          rcases a1 with rfl | rfl <;> rcases a2 with h | h <;> cases h
        · have hd0_not : d0 ∉ C1 ∪ Q := by
            have hd0AB : d0 ∈ A ∪ B := hDsubAB (Finset.mem_image.mpr ⟨⟨0, hdl0⟩, Finset.mem_univ _, rfl⟩)
            rw [Finset.mem_union] at hd0AB ⊢
            rintro (h | h)
            · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj C1 hC1 A hA hC1A) h)
                (Finset.disjoint_left.mp (hP_disj C1 hC1 B hB hC1B) h)
            · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj Q hQ A hA hQA) h)
                (Finset.disjoint_left.mp (hP_disj Q hQ B hB hQB) h)
          rcases hgdQ.1 d0 with hmem | ⟨w, hw, hadj⟩
          · exact hd0_not hmem
          · have hwr := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ w).mp hadj
            rw [Finset.mem_coe, Finset.mem_union, hC1eq, Finset.mem_singleton] at hw
            rcases hw with h | h
            · rw [h] at hwr; simp [root] at hwr
            · dsimp only at hwr; dsimp only [root] at haQ; exact haQ (hwr ▸ h)
  · have hC1_2 : C1.card = 2 := by omega
    have hsing3 : ∀ Z ∈ P, Z ≠ A → Z ≠ B → Z ≠ C1 → Z.card = 1 := by
      intro Z hZ hZA hZB hZC1
      have hsub : ({A, B, C1, Z} : Finset (Finset _)) ⊆ P := by
        intro W hW; simp at hW; rcases hW with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun W : Finset _ => W.card - 1) hsub
      rw [Finset.sum_insert (by simp [hAB, hC1A.symm, hZA.symm]),
        Finset.sum_insert (by simp [hC1B.symm, hZB.symm]),
        Finset.sum_pair hZC1.symm] at hle
      have := (hP_ne Z hZ).card_pos; omega
    by_cases hd2C1 : d2 ∈ C1
    · have hC1eq : C1 = {Sum.inl 1, d2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp at hz; rcases hz with rfl | rfl; exact h1C1; exact hd2C1
        · rw [Finset.card_pair (by simp [d2]), hC1_2]
      have ha_notC1 : root ∉ C1 := by rw [hC1eq]; simp [root, d2]
      have hReq : R = {root} := Finset.card_eq_one.mp (hsing3 R hR hAR.symm hBR.symm (fun h => ha_notC1 (h ▸ haR)))
        |>.elim fun z hz => by rw [hz] at haR; simp at haR; subst haR; exact hz
      rcases hP_partner C1 hC1 with ⟨Q, hQ, hQC1, _, hgdQ⟩
      by_cases hQA : Q = A
      · subst Q
        exact c3_02_case_d1_C1_pair k dl cl_arr hk hdl0 hdl2 hcl P hP_ne hP_disj hP_partner
          A B C1 R hA hB hC1 hR hAB hC1A.symm hsing3 ha_notA hC1eq hReq (by omega)
          (by rw [Finset.union_comm]; exact hgdQ.1)
      · by_cases hQB : Q = B
        · subst Q
          exact c3_02_case_d1_C1_pair k dl cl_arr hk hdl0 hdl2 hcl P hP_ne hP_disj hP_partner
            B A C1 R hB hA hC1 hR hAB.symm hC1B.symm (fun Z hZ h1 h2 h3 => hsing3 Z hZ h2 h1 h3)
            ha_notB hC1eq hReq (by omega) (by rw [Finset.union_comm]; exact hgdQ.1)
        · rcases Finset.card_eq_one.mp (hsing3 Q hQ hQA hQB hQC1) with ⟨v, hQv⟩
          by_cases hvr : v = root
          · subst hvr
            have hdom' : dom G ((insert root C1 : Finset _) : Set _) := by
              have heq : C1 ∪ Q = insert root C1 := by rw [hQv, Finset.union_comm, Finset.singleton_union]
              rw [← heq]; exact hgdQ.1
            rcases (c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl C1 hdom').1 with ⟨z, hz⟩
            rw [Finset.mem_inter, hC1eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.1 with rfl | rfl <;> simp [d2] at hz
          · have hd0_not : d0 ∉ C1 ∪ Q := by
              have hd0AB : d0 ∈ A ∪ B := hDsubAB (Finset.mem_image.mpr ⟨⟨0, hdl0⟩, Finset.mem_univ _, rfl⟩)
              rw [Finset.mem_union] at hd0AB ⊢
              rintro (h | h)
              · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj C1 hC1 A hA hC1A) h)
                  (Finset.disjoint_left.mp (hP_disj C1 hC1 B hB hC1B) h)
              · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj Q hQ A hA hQA) h)
                  (Finset.disjoint_left.mp (hP_disj Q hQ B hB hQB) h)
            rcases hgdQ.1 d0 with hmem | ⟨w, hw, hadj⟩
            · exact hd0_not hmem
            · have hwr := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ w).mp hadj
              rw [Finset.mem_coe, Finset.mem_union, hQv, Finset.mem_singleton] at hw
              rcases hw with h | rfl
              · dsimp only at hwr; dsimp only [root] at ha_notC1; exact ha_notC1 (hwr ▸ h)
              · exact hvr hwr
    · rcases hP_cover d2 with ⟨Cd2, hCd2, hd2_mem⟩
      have hCd2A : Cd2 ≠ A := fun h => hd2notAB (Finset.mem_union_left B (h ▸ hd2_mem))
      have hCd2B : Cd2 ≠ B := fun h => hd2notAB (Finset.mem_union_right A (h ▸ hd2_mem))
      have hCd2C1 : Cd2 ≠ C1 := fun h => hd2C1 (h ▸ hd2_mem)
      have hCd2_1 := hsing3 Cd2 hCd2 hCd2A hCd2B hCd2C1
      have hCd2eq : Cd2 = {d2} := Finset.card_eq_one.mp hCd2_1 |>.elim fun z hz => by
        rw [hz] at hd2_mem; simp at hd2_mem; subst hd2_mem; exact hz
      rcases hP_partner Cd2 hCd2 with ⟨Q, hQ, _, _, hgdQ⟩
      by_cases hQA : Q = A
      · subst Q
        have ha_not : root ∉ Cd2 ∪ A := by
          rw [Finset.mem_union, hCd2eq, Finset.mem_singleton]; push Not; exact ⟨by simp [root, d2], ha_notA⟩
        have hle := Finset.card_union_le Cd2 A
        exact c3_02_dom_no_a_nod2 k dl cl_arr hdl1 hdl2 hcl (Cd2 ∪ A) ha_not hgdQ.1 (by omega)
          (Finset.mem_union_left A hd2_mem)
      · by_cases hQB : Q = B
        · subst Q
          have ha_not : root ∉ Cd2 ∪ B := by
            rw [Finset.mem_union, hCd2eq, Finset.mem_singleton]; push Not; exact ⟨by simp [root, d2], ha_notB⟩
          have hle := Finset.card_union_le Cd2 B
          exact c3_02_dom_no_a_nod2 k dl cl_arr hdl1 hdl2 hcl (Cd2 ∪ B) ha_not hgdQ.1 (by omega)
            (Finset.mem_union_left B hd2_mem)
        · by_cases hQC1 : Q = C1
          · subst Q
            by_cases haC1 : root ∈ C1
            · have hC1eq : C1 = {Sum.inl 1, root} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro z hz; simp at hz; rcases hz with rfl | rfl; exact h1C1; exact haC1
                · rw [Finset.card_pair (by simp [root]), hC1_2]
              have hdom' : dom G ((insert root ({Sum.inl 1, d2} : Finset _) : Finset _) : Set _) := by
                have heq : Cd2 ∪ C1 = insert root {Sum.inl 1, d2} := by rw [hCd2eq, hC1eq]; ext z; simp; tauto
                rw [← heq]; exact hgdQ.1
              rcases (c3_02_dom_with_a_hits k dl cl_arr hk hdl2 hcl {Sum.inl 1, d2} hdom').1 with ⟨z, hz⟩
              rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl <;> simp [d2] at hz
            · have hd0_not : d0 ∉ Cd2 ∪ C1 := by
                have hd0AB : d0 ∈ A ∪ B := hDsubAB (Finset.mem_image.mpr ⟨⟨0, hdl0⟩, Finset.mem_univ _, rfl⟩)
                rw [Finset.mem_union] at hd0AB ⊢
                rintro (h | h)
                · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj Cd2 hCd2 A hA hCd2A) h)
                    (Finset.disjoint_left.mp (hP_disj Cd2 hCd2 B hB hCd2B) h)
                · exact hd0AB.elim (Finset.disjoint_left.mp (hP_disj C1 hC1 A hA hC1A) h)
                    (Finset.disjoint_left.mp (hP_disj C1 hC1 B hB hC1B) h)
              rcases hgdQ.1 d0 with hmem | ⟨w, hw, hadj⟩
              · exact hd0_not hmem
              · have hwr := (uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ w).mp hadj
                rw [Finset.mem_coe, Finset.mem_union, hCd2eq, Finset.mem_singleton] at hw
                rcases hw with h | h
                · rw [h] at hwr; simp [root, d2] at hwr
                · dsimp only at hwr; dsimp only [root] at haC1; exact haC1 (hwr ▸ h)
          · have hQc := hsing3 Q hQ hQA hQB hQC1
            have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl (Cd2 ∪ Q) hgdQ.1
            have hle := Finset.card_union_le Cd2 Q; omega


private lemma family_c3_02
    (k : ℕ) (dl : Fin 3 → ℕ) (cl_arr : Fin k → ℕ)
    (hk : 1 ≤ k) (hdl : ∀ i, 0 < dl i ↔ i ∈ ({0, 2} : Set (Fin 3))) (hcl : ∀ j, 0 < cl_arr j) :
    let G := uGraph 3 0 0 k dl cl_arr
    let root : UVertex 3 0 k dl cl_arr := Sum.inl 0
    let bound := Nat.card (UVertex 3 0 k dl cl_arr) - Nat.card {v // G.Adj root v} + 1
    (∃ blocks, isGCP G blocks ∧ bCount blocks = bound) ∧
      (∀ blocks, isGCP G blocks → bCount blocks ≤ bound) := by
  classical
  intro G root bound
  let j0 : Fin k := ⟨0, hk⟩
  let l0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inr ⟨j0, ⟨0, hcl j0⟩⟩))
  have hdl0 : 0 < dl 0 := (hdl 0).mpr (by simp)
  have hdl1 : dl 1 = 0 := by
    by_contra h
    have := (hdl 1).mp (Nat.pos_of_ne_zero h); simp at this
  have hdl2 : 0 < dl 2 := (hdl 2).mpr (by simp)
  let d0 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨0, ⟨0, hdl0⟩⟩))
  let d2 : UVertex 3 0 k dl cl_arr := Sum.inr (Sum.inr (Sum.inl ⟨2, ⟨0, hdl2⟩⟩))
  have hdeg_root : G.degree root = 2 + k + dl 0 := by
    dsimp only [G, root]; rw [uDeg_core, uCoreDeg_eq, coreDeg_c3]; simp
  have hcard_V : Fintype.card (UVertex 3 0 k dl cl_arr) =
      3 + k + (∑ i : Fin 3, dl i) + (∑ j : Fin k, cl_arr j) := uVertex_card 3 0 k dl cl_arr
  have hsum_cl : k ≤ ∑ j : Fin k, cl_arr j := uSum_cl_ge k cl_arr hcl
  have hsum_dl : ∑ i : Fin 3, dl i = dl 0 + dl 2 := by rw [Fin.sum_univ_three, hdl1]; omega
  have hadj01 : G.Adj root (Sum.inl 1) := (uAdj_core_iff 0 1).mpr (by decide)
  have hadj02 : G.Adj root (Sum.inl 2) := (uAdj_core_iff 0 2).mpr (by decide)
  have hN_dom : dom G {x | G.Adj root x} := by
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact Or.inr ⟨Sum.inl 1, hadj01, hadj01⟩
      · exact Or.inl hadj01
      · exact Or.inl hadj02
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact Or.inl ⟨by simp, Or.inl rfl⟩
      · rcases leaf with ⟨i, t⟩
        fin_cases i
        · exact Or.inl ⟨by simp, Or.inl rfl⟩
        · have hlt : t.val < dl 1 := t.isLt; omega
        · exact Or.inr ⟨Sum.inl 2, hadj02, ⟨by simp, Or.inr rfl⟩⟩
      · rcases leaf with ⟨j, t⟩
        exact Or.inr ⟨Sum.inr (Sum.inl j), ⟨by simp, Or.inl rfl⟩, ⟨by simp, Or.inr rfl⟩⟩
  have h_no_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj u v := by
    intro v
    cases v with
    | inl i =>
      exact ⟨l0, by simp [l0], fun h => by
        have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp h; cases this⟩
    | inr r =>
      rcases r with j | (leaf | leaf)
      · exact ⟨d2, by simp [d2], fun h => by have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp h; cases this⟩
      · exact ⟨l0, by simp [l0], fun h => by have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ _).mp h; cases this⟩
      · exact ⟨d2, by simp [d2], fun h => by have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp h; cases this⟩
  have h_no_common : ∀ u, u ≠ root → ∃ x, G.Adj root x ∧ ¬ G.Adj u x := fun u hu =>
    ⟨d0, ⟨by simp [d0], Or.inl rfl⟩, fun h => hu ((uAdj_dleaf_iff ⟨0, ⟨0, hdl0⟩⟩ u).mp (G.adj_symm h))⟩
  refine ⟨gc_lower_bound G root ⟨Sum.inl 1, hadj01⟩ hN_dom h_no_univ h_no_common, ?_⟩
  have hNw_not_dom : ∀ w : UVertex 3 0 k dl cl_arr, w ≠ root → ¬ dom G {x | G.Adj w x} := by
    intro w hwa hdom
    cases w with
    | inl i =>
      rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
      · have := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ (Sum.inl i)).mp (G.adj_symm hmem); cases this
      · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
        subst hxj
        rcases (uAdj_child_iff j0 (Sum.inl i)).mp (G.adj_symm hx) with h1 | ⟨_, h1⟩
        · exact hwa h1
        · cases h1
    | inr r =>
      rcases r with j | (leaf | leaf)
      · rcases hdom d2 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp (G.adj_symm hmem); cases this
        · have hx2 := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ x).mp hadj
          subst hx2
          rcases (uAdj_child_iff j (Sum.inl 2)).mp hx with h1 | ⟨_, h1⟩
          · injection h1 with h2; exact absurd h2 (by decide)
          · cases h1
      · rcases hdom l0 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_dleaf_iff leaf l0).mp hmem; dsimp only [l0] at this; cases this
        · have hxj := (uAdj_cleaf_iff ⟨j0, ⟨0, hcl j0⟩⟩ x).mp hadj
          subst hxj; have := (uAdj_dleaf_iff leaf _).mp hx; cases this
      · rcases hdom d2 with hmem | ⟨x, hx, hadj⟩
        · have := (uAdj_cleaf_iff leaf d2).mp hmem; dsimp only [d2] at this; cases this
        · have hxj := (uAdj_cleaf_iff leaf x).mp hx; subst hxj
          have := (uAdj_dleaf_iff ⟨2, ⟨0, hdl2⟩⟩ _).mp hadj; cases this
  intro blocks ⟨hpart, hpartner⟩
  have hn_eq : Nat.card (UVertex 3 0 k dl cl_arr) = Fintype.card (UVertex 3 0 k dl cl_arr) := Nat.card_eq_fintype_card
  have hd_eq : Nat.card {v : UVertex 3 0 k dl cl_arr // G.Adj root v} = G.degree root := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  dsimp only [bound]; rw [hn_eq, hd_eq]
  rcases partition_finset_sum blocks hpart with ⟨P, hP_ne, hP_mem, hP_surj, hP_disj, hP_card, hP_sum⟩
  rw [← hP_card]
  by_contra hgt; push Not at hgt
  set n := Fintype.card (UVertex 3 0 k dl cl_arr)
  set d := G.degree root
  have hdef_sum := deficit_sum P hP_ne; rw [hP_sum] at hdef_sum
  have hdef_le : P.sum (fun Z => Z.card - 1) ≤ d - 2 := by omega
  have hP_partner : ∀ X ∈ P, ∃ Y ∈ P, Y ≠ X ∧ ¬ gdom G (X : Set _) ∧ gdom G ((X ∪ Y : Finset _) : Set _) := by
    intro X hX
    rcases hpartner (X : Set _) (hP_mem X hX) with ⟨BS, hBS, hBA, _, hngA, _, hgd⟩
    rcases hP_surj BS hBS with ⟨Y, hY, hYS⟩
    exact ⟨Y, hY, fun heq => hBA (heq ▸ hYS.symm), hngA, by rw [Finset.coe_union, hYS]; exact hgd⟩
  have hP_cover : ∀ v : UVertex 3 0 k dl cl_arr, ∃ X ∈ P, v ∈ X := by
    intro v; rcases hpart.2 v with ⟨XS, ⟨hXS, hvXS⟩, _⟩
    rcases hP_surj XS hXS with ⟨X, hX, hXeq⟩
    exact ⟨X, hX, by rw [← Finset.mem_coe, hXeq]; exact hvXS⟩
  have hP_not_dom : ∀ X ∈ P, ¬ dom G (X : Set _) := by
    intro X hX hdomX
    rcases hP_partner X hX with ⟨_, _, _, hngX, _⟩
    have hndomc : ¬ dom Gᶜ (X : Set _) := fun hc => hngX ⟨hdomX, hc⟩
    unfold dom at hndomc; push Not at hndomc
    rcases hndomc with ⟨u, huX, hall⟩
    have hXsub : ∀ x ∈ X, G.Adj u x := fun x hx => by
      by_contra hn; exact hall x hx ⟨fun h => huX (h ▸ hx), hn⟩
    have hu_eq : u = root := by
      by_contra hne
      exact hNw_not_dom u hne fun v => (hdomX v).elim (fun hv => Or.inl (hXsub v hv))
        (fun ⟨x, hx, hadj⟩ => Or.inr ⟨x, hXsub x hx, hadj⟩)
    subst hu_eq
    have hXge := c3_02_dom_no_a k dl cl_arr hdl0 hdl2 hcl X huX hdomX
    have hXle : X.card - 1 ≤ P.sum (fun Z => Z.card - 1) :=
      Finset.single_le_sum (f := fun Z : Finset _ => Z.card - 1) (fun _ _ => Nat.zero_le _) hX
    have hXcard : X.card = d - 1 := by omega
    have h1notX : Sum.inl 1 ∉ X := fun h1X =>
      absurd (c3_02_dom_no_a_no1 k dl cl_arr hdl2 hcl X huX hdomX h1X) (by omega)
    have hother_sing : ∀ Z ∈ P, Z ≠ X → Z.card = 1 := by
      intro Z hZ hZX
      have hsub : ({X, Z} : Finset (Finset _)) ⊆ P := by
        intro W hW; simp at hW; rcases hW with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun W : Finset _ => W.card - 1) hsub
      rw [Finset.sum_pair hZX.symm] at hle
      have := (hP_ne Z hZ).card_pos; omega
    rcases hP_cover (Sum.inl 1) with ⟨C1, hC1, h1C1⟩
    have hC1c := hother_sing C1 hC1 (fun h => h1notX (h ▸ h1C1))
    have hC1eq : C1 = {Sum.inl 1} := Finset.card_eq_one.mp hC1c |>.elim fun z hz => by
      rw [hz] at h1C1; simp at h1C1; subst h1C1; exact hz
    rcases hP_partner C1 hC1 with ⟨Y, hY, _, _, hgd⟩
    by_cases hYX : Y = X
    · subst hYX
      rcases hgd.2 root with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_union, hC1eq] at hmem
        rcases hmem with h | h
        · simp [root] at h
        · exact huX h
      · rw [Finset.mem_coe, Finset.mem_union, hC1eq] at hw
        rcases hw with h | h
        · simp at h; subst h; exact hadj.2 hadj01
        · exact hadj.2 (hXsub w h)
    · have hYc := hother_sing Y hY hYX
      have h3 := c3_02_gamma3 k dl cl_arr hk hdl0 hdl2 hcl (C1 ∪ Y) hgd.1
      have hle := Finset.card_union_le C1 Y; omega
  rcases hP_cover root with ⟨R, hR, haR⟩
  have hR_not_dom := hP_not_dom R hR
  have hexAB : ∃ A ∈ P, ∃ B ∈ P, A ≠ R ∧ B ≠ R ∧ A ≠ B ∧ gdom G ((A ∪ B : Finset _) : Set _) := by
    by_contra hall; push Not at hall
    unfold dom at hR_not_dom; push Not at hR_not_dom
    rcases hR_not_dom with ⟨x, hxR, hx_nadj⟩
    have hdeg_x : G.degree x = 1 := by
      cases x with
      | inl i =>
        fin_cases i
        · exact (hxR haR).elim
        · exact (hx_nadj root haR (G.adj_symm hadj01)).elim
        · exact (hx_nadj root haR (G.adj_symm hadj02)).elim
      | inr r =>
        rcases r with j | (leaf | leaf)
        · exact (hx_nadj root haR ⟨by simp, Or.inr rfl⟩).elim
        · exact uDeg_dleaf leaf
        · exact uDeg_cleaf leaf
    let Nx : Finset (UVertex 3 0 k dl cl_arr) := insert x (G.neighborFinset x)
    have hNx_card : Nx.card ≤ 2 := by
      dsimp only [Nx]
      have := Finset.card_insert_le x (G.neighborFinset x)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this; omega
    have hhit : ∀ Y ∈ P.erase R, (Y ∩ Nx).Nonempty := by
      intro Y hY
      rcases Finset.mem_erase.mp hY with ⟨hYR, hYP⟩
      rcases hP_partner Y hYP with ⟨Z, hZ, hZY, _, hgd⟩
      have hZR : Z = R := by by_contra hne; exact hall Y hYP Z hZ hYR hne hZY.symm hgd
      subst hZR
      rcases hgd.1 x with hmem | ⟨w, hw, hadj⟩
      · rw [Finset.mem_coe, Finset.mem_union] at hmem
        rcases hmem with h | h
        · exact ⟨x, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
        · exact (hxR h).elim
      · rw [Finset.mem_coe, Finset.mem_union] at hw
        rcases hw with h | h
        · exact ⟨w, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem ((G.mem_neighborFinset x w).mpr hadj)⟩⟩
        · exact (hx_nadj w h hadj).elim
    let f : ∀ Y ∈ P.erase R, UVertex 3 0 k dl cl_arr := fun Y hY => (hhit Y hY).choose
    have hf_mem : ∀ Y (hY : Y ∈ P.erase R), f Y hY ∈ Nx := fun Y hY =>
      (Finset.mem_inter.mp (hhit Y hY).choose_spec).2
    have hf_in : ∀ Y (hY : Y ∈ P.erase R), f Y hY ∈ Y := fun Y hY =>
      (Finset.mem_inter.mp (hhit Y hY).choose_spec).1
    have hcard_er : (P.erase R).card ≤ Nx.card :=
      Finset.card_le_card_of_injOn (fun Y => if h : Y ∈ P.erase R then f Y h else x)
        (fun Y hY => by
          have hY' : Y ∈ P.erase R := hY
          simp only [Finset.mem_coe, dif_pos hY']; exact hf_mem Y hY')
        (fun Y1 h1 Y2 h2 heq => by
          have h1' : Y1 ∈ P.erase R := h1
          have h2' : Y2 ∈ P.erase R := h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj Y1 (Finset.mem_of_mem_erase h1') Y2 (Finset.mem_of_mem_erase h2') hne)
            (hf_in Y1 h1') (heq ▸ hf_in Y2 h2'))
    have := Finset.card_erase_of_mem hR; omega
  rcases hexAB with ⟨A, hA, B, hB, hAR, hBR, hAB, hgdAB⟩
  have hdisjAB : Disjoint A B := hP_disj A hA B hB hAB
  have ha_notA : root ∉ A := fun h => Finset.disjoint_left.mp (hP_disj A hA R hR hAR) h haR
  have ha_notB : root ∉ B := fun h => Finset.disjoint_left.mp (hP_disj B hB R hR hBR) h haR
  have ha_notAB : root ∉ A ∪ B := by rw [Finset.mem_union]; tauto
  have hAB_ge : d - 1 ≤ (A ∪ B).card := by
    have := c3_02_dom_no_a k dl cl_arr hdl0 hdl2 hcl (A ∪ B) ha_notAB hgdAB.1; omega
  have hAB_def := two_blocks_card_le P A B hA hB hAB
  have hApos := (hP_ne A hA).card_pos
  have hBpos := (hP_ne B hB).card_pos
  have hAB_card_eq : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
  by_cases hsum_eq : A.card + B.card = d
  · have hdefAB : (A.card - 1) + (B.card - 1) = P.sum (fun Z => Z.card - 1) := by omega
    have hsing := eq_deficit_implies_other_singleton P hP_ne A B hA hB hAB hdefAB
    have hReq : R = {root} := Finset.card_eq_one.mp (hsing R hR hAR.symm hBR.symm) |>.elim fun z hz => by
      rw [hz] at haR; simp at haR; subst haR; exact hz
    rcases hP_partner R hR with ⟨Q, hQ, _, _, hgdRQ⟩
    have hQge2 := c3_02_dom_with_a k dl cl_arr hk hdl2 hcl Q (by simpa [hReq, Finset.singleton_union] using hgdRQ.1)
    by_cases hQA : Q = A
    · subst Q
      exact c3_02_case_eq k dl cl_arr hk hdl0 hdl1 hdl2 hcl P hP_ne hP_disj hP_cover hP_partner hP_not_dom
        (by omega) A B hA hB hAB ha_notA ha_notB (by omega) hgdAB.1
        (by simpa [hReq, Finset.singleton_union] using hgdRQ.1)
    · by_cases hQB : Q = B
      · subst Q
        exact c3_02_case_eq k dl cl_arr hk hdl0 hdl1 hdl2 hcl P hP_ne hP_disj hP_cover hP_partner hP_not_dom
          (by omega) B A hB hA hAB.symm ha_notB ha_notA (by omega)
          (by rw [Finset.union_comm]; exact hgdAB.1)
          (by simpa [hReq, Finset.singleton_union] using hgdRQ.1)
      · have := hsing Q hQ hQA hQB; omega
  · exact c3_02_case_d1 k dl cl_arr hk hdl0 hdl1 hdl2 hcl P hP_ne hP_disj hP_cover hP_partner
      (by omega) A B R hA hB hR hAR hBR hAB haR ha_notA ha_notB (by omega) hgdAB

private lemma hadj_eq_uOriented (cl ec : ℕ) (center : Fin (cl + ec)) (k : ℕ)
    (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ)
    (x y : UVertex cl ec k dl cl_arr) :
    (match x, y with
      | Sum.inl i, Sum.inl j =>
          (i.val < cl ∧ j.val < cl ∧
            (j.val = i.val + 1 ∨ (i.val + 1 = cl ∧ j.val = 0))) ∨
          (cl ≤ i.val ∧ j.val = 0)
      | Sum.inl i, Sum.inr (Sum.inl _) => i = center
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inl leaf)) => i = leaf.1
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr leaf)) => j = leaf.1
      | _, _ => False) ↔ uOriented cl ec center k dl cl_arr x y := by
  rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl

private lemma graph_eq_uGraph (cl ec : ℕ) (center : Fin (cl + ec)) (k : ℕ)
    (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ)
    (G : SimpleGraph (UVertex cl ec k dl cl_arr))
    (hAdj : ∀ x y, G.Adj x y ↔ (uGraph cl ec center k dl cl_arr).Adj x y) :
    G = uGraph cl ec center k dl cl_arr := by
  ext x y; exact hAdj x y

private lemma htr_uGraph (cl ec : ℕ) (center : Fin (cl + ec)) (k : ℕ)
    (dl : Fin (cl + ec) → ℕ) (cl_arr : Fin k → ℕ)
    (G : SimpleGraph (UVertex cl ec k dl cl_arr))
    (hAdj : ∀ x y, G.Adj x y ↔ (uGraph cl ec center k dl cl_arr).Adj x y)
    (hres :
      (∃ blocks, isGCP (uGraph cl ec center k dl cl_arr) blocks ∧
          bCount blocks = Nat.card (UVertex cl ec k dl cl_arr) -
            Nat.card {v // (uGraph cl ec center k dl cl_arr).Adj (Sum.inl center) v} + 1) ∧
        (∀ blocks, isGCP (uGraph cl ec center k dl cl_arr) blocks →
          bCount blocks ≤ Nat.card (UVertex cl ec k dl cl_arr) -
            Nat.card {v // (uGraph cl ec center k dl cl_arr).Adj (Sum.inl center) v} + 1)) :
    (∃ blocks, isGCP G blocks ∧
        bCount blocks = Nat.card (UVertex cl ec k dl cl_arr) -
          Nat.card {v // G.Adj (Sum.inl center) v} + 1) ∧
      (∀ blocks, isGCP G blocks →
        bCount blocks ≤ Nat.card (UVertex cl ec k dl cl_arr) -
          Nat.card {v // G.Adj (Sum.inl center) v} + 1) := by
  rw [graph_eq_uGraph cl ec center k dl cl_arr G hAdj]
  exact hres

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 ∅ (by simp) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 {0} (by intro i hi; simp at hi; exact Or.inl hi) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 {4} (by intro i hi; simp at hi; exact Or.inr (Or.inr hi)) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 {0, 4} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 {1, 4} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 5 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c5 {0, 1, 4} (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> tauto) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 4 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c4 {0, 1, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> tauto)
        (by simp) k dl cl (Or.inr ⟨by simp, by simp⟩) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 4 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c4 {3} (by intro i hi; simp at hi; exact Or.inr (Or.inr hi))
        (by simp) k dl cl (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 4 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c4 {0, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto)
        (by simp) k dl cl (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 4 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c4 {1, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto)
        (by simp) k dl cl (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 4 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c4 {0, 1, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> tauto)
        (by simp) k dl cl (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c3_02 k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c3_both {1, 2} (by simp) (by simp) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 0 0 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_c3_both {0, 1, 2} (by simp) (by simp) k dl cl hk hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 {3} (by intro i hi; simp at hi; exact Or.inr hi)
        k dl cl (by omega) (Or.inr (by simp)) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 ∅ (by simp)
        k dl cl (by omega) (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 {3} (by intro i hi; simp at hi; exact Or.inr hi)
        k dl cl (by omega) (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 {0, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto)
        k dl cl (by omega) (Or.inr (by simp)) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 {0} (by intro i hi; simp at hi; exact Or.inl hi)
        k dl cl (by omega) (Or.inl hk) hdl hcl)
  · intro k dl cl hk hdl hcl
    exact htr_uGraph 3 1 3 k dl cl _ (fun x y => by rcases x with i | (j | (l | l)) <;> rcases y with i' | (j' | (l' | l')) <;> rfl)
      (family_off_c3 {0, 3} (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> tauto)
        k dl cl (by omega) (Or.inl hk) hdl hcl)
