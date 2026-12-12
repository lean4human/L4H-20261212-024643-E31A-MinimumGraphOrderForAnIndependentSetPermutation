import Target

open Finset
open scoped BigOperators

private def IndependentOrder.independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private noncomputable def IndependentOrder.count {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Nat.card {S : Finset V // S.card = r ∧ IndependentOrder.independent G S}

private def IndependentOrder.realizes {n m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (G : SimpleGraph (Fin n)) : Prop :=
  (∃ S : Finset (Fin n), S.card = m + 1 ∧ IndependentOrder.independent G S) ∧
  (∀ S : Finset (Fin n), IndependentOrder.independent G S → S.card ≤ m + 1) ∧
  ∀ i j : Fin (m + 1), i ≤ j →
    IndependentOrder.count G ((π i).val + 1) ≤ IndependentOrder.count G ((π j).val + 1)

private def IndependentOrder.localOK {P C : Type*} (S : Finset (P × C)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y

-- Choose the occupied cliques, then one vertex from each chosen clique.
private theorem IndependentOrder.local_count (p t r : ℕ) :
    Nat.card {S : Finset (Fin p × Fin t) // S.card = r ∧ IndependentOrder.localOK S} =
      p.choose r * t ^ r := by
  classical
  let parts := (univ : Finset (Fin p)).powersetCard r
  let B := {S : Finset (Fin p × Fin t) // S.card = r ∧ IndependentOrder.localOK S}
  have hproj (s : B) : s.val.image Prod.fst ∈ parts := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_image_of_injOn (show Set.InjOn Prod.fst (↑s.val : Set _) from
      fun _ hx _ hy h => s.property.2 _ hx _ hy h), s.property.1]
  let mk (a : ↥parts) (f : ↥a.val → Fin t) :=
    univ.map (show ↥a.val ↪ Fin p × Fin t from ⟨fun x => (x.val,f x),
      fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩)
  have hmk_card (a : ↥parts) (f : ↥a.val → Fin t) : (mk a f).card = r := by
    simp only [mk, card_map, card_univ, Fintype.card_coe]
    exact (mem_powersetCard.mp a.property).2
  have hmk_ok (a : ↥parts) (f : ↥a.val → Fin t) : IndependentOrder.localOK (mk a f) := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have hij : i = j := Subtype.ext h
    subst j
    rfl
  let build (af : Σ a : ↥parts, ↥a.val → Fin t) : B :=
    ⟨mk af.1 af.2, hmk_card _ _, hmk_ok _ _⟩
  have proj_mk (a : ↥parts) (f : ↥a.val → Fin t) : (mk a f).image Prod.fst = a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact i.property
    · intro hx
      exact mem_image.mpr ⟨(x,f ⟨x,hx⟩), mem_map.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩,rfl⟩
  have hbi : Function.Bijective build := by
    constructor
    · rintro ⟨a,f⟩ ⟨b,g⟩ h
      have h' : mk a f = mk b g := congrArg Subtype.val h
      have hab : a = b := Subtype.ext ((proj_mk a f).symm.trans
        ((congrArg (fun s => s.image Prod.fst) h').trans (proj_mk b g)))
      subst b
      suffices hfg : f = g by subst g; rfl
      funext i
      have hi : (i.val,f i) ∈ mk a g := h' ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      have hji : j = i := Subtype.ext (congrArg Prod.fst hj)
      subst j
      exact (congrArg Prod.snd hj).symm
    · intro s
      let a : ↥parts := ⟨s.val.image Prod.fst, hproj s⟩
      have hchoose (x : ↥a.val) : ∃ y : Fin p × Fin t, y ∈ s.val ∧ y.1 = x.val :=
        mem_image.mp x.property
      let f (x : ↥a.val) := (Classical.choose (hchoose x)).2
      refine ⟨⟨a,f⟩, Subtype.ext (Finset.ext fun x => ?_)⟩
      change x ∈ mk a f ↔ x ∈ s.val
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        have hy := Classical.choose_spec (hchoose i)
        change (i.val,f i) ∈ s.val
        rw [show (i.val,f i) = Classical.choose (hchoose i) from Prod.ext hy.2.symm rfl]
        exact hy.1
      · intro hx
        let i : ↥a.val := ⟨x.1, mem_image_of_mem _ hx⟩
        have hy := Classical.choose_spec (hchoose i)
        have hyx := s.property.2 _ hy.1 _ hx hy.2
        refine mem_map.mpr ⟨i,mem_univ _,?_⟩
        change (i.val,f i) = x
        have hsecond := congrArg Prod.snd hyx
        exact Prod.ext rfl hsecond
  have hcard := Nat.card_congr (Equiv.ofBijective build hbi)
  change Nat.card B = _
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hh (a : ↥parts) : a.val.card = r := (mem_powersetCard.mp a.property).2
  simp [hh, parts, card_powersetCard, Nat.mul_comm]

private def IndependentOrder.joinGraph {B : Type*} {V : B → Type*}
    (P : ∀ b, V b → ℕ) : SimpleGraph (Sigma V) where
  Adj x y := x ≠ y ∧ (x.1 ≠ y.1 ∨ P x.1 x.2 = P y.1 y.2)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.imp Ne.symm Eq.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def IndependentOrder.fiber {B : Type*} (V : B → Type*) (b : B) : V b ↪ Sigma V :=
  ⟨Sigma.mk b, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

private theorem IndependentOrder.mem_same_block {B : Type*} {V : B → Type*}
    {P : ∀ b, V b → ℕ} {S : Finset (Sigma V)}
    (hS : IndependentOrder.independent (IndependentOrder.joinGraph P) S)
    {u v : Sigma V} (hu : u ∈ S) (hv : v ∈ S) : u.1 = v.1 := by
  by_contra h
  exact hS _ hu _ hv ⟨fun he => h (congrArg Sigma.fst he), Or.inl h⟩

private theorem IndependentOrder.independent_fiber {B : Type*} {V : B → Type*}
    {P : ∀ b, V b → ℕ} (b : B) (S : Finset (V b)) :
    IndependentOrder.independent (IndependentOrder.joinGraph P)
      (S.map (IndependentOrder.fiber V b)) ↔
      ∀ x ∈ S, ∀ y ∈ S, P b x = P b y → x = y := by
  constructor
  · intro h x hx y hy he
    by_contra hne
    apply h _ (mem_map.mpr ⟨x,hx,rfl⟩) _ (mem_map.mpr ⟨y,hy,rfl⟩)
    exact ⟨fun hab => hne ((IndependentOrder.fiber V b).injective hab), Or.inr he⟩
  · intro h x hx y hy ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    rcases ha.2 with hne | he
    · exact hne rfl
    · exact ha.1 (congrArg (IndependentOrder.fiber V b) (h u hu v hv he))

private theorem IndependentOrder.independent_decompose {B : Type*} {V : B → Type*}
    [∀ b, Fintype (V b)] {P : ∀ b, V b → ℕ} {S : Finset (Sigma V)}
    (hS : IndependentOrder.independent (IndependentOrder.joinGraph P) S) (hne : S.Nonempty) :
    ∃ (b : B) (T : Finset (V b)), T.map (IndependentOrder.fiber V b) = S := by
  classical
  obtain ⟨u,hu⟩ := hne
  refine ⟨u.1, univ.filter (fun x => IndependentOrder.fiber V u.1 x ∈ S), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hv).2
  · intro hx
    have hb := IndependentOrder.mem_same_block hS hu hx
    obtain ⟨c,y⟩ := x
    change u.1 = c at hb
    subst c
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

private abbrev IndependentOrder.Block {m : ℕ} (c : Fin (m + 1) → ℕ) :=
  Σ j : Fin (m + 1), Fin (c j)

private abbrev IndependentOrder.Vertex {m : ℕ} (c : Fin (m + 1) → ℕ) (t : ℕ) :=
  Σ b : IndependentOrder.Block c, Fin (b.1.val + 1) × Fin t

private def IndependentOrder.graph {m : ℕ} (c : Fin (m + 1) → ℕ) (t : ℕ) :
    SimpleGraph (IndependentOrder.Vertex c t) :=
  IndependentOrder.joinGraph (fun _ x => x.1.val)

private theorem IndependentOrder.fiber_ok {m t : ℕ} {c : Fin (m + 1) → ℕ}
    (b : IndependentOrder.Block c) (T : Finset (Fin (b.1.val + 1) × Fin t)) :
    IndependentOrder.independent (IndependentOrder.graph c t)
      (T.map (IndependentOrder.fiber (fun b => Fin (b.1.val + 1) × Fin t) b)) ↔
      IndependentOrder.localOK T := by
  rw [IndependentOrder.graph, IndependentOrder.independent_fiber]
  exact ⟨fun h x hx y hy hxy => h x hx y hy (congrArg Fin.val hxy),
    fun h x hx y hy hxy => h x hx y hy (Fin.ext hxy)⟩

private theorem IndependentOrder.graph_count {m : ℕ}
    (c : Fin (m + 1) → ℕ) (t r : ℕ) (hr : 0 < r) :
    IndependentOrder.count (IndependentOrder.graph c t) r =
      ∑ j : Fin (m + 1), c j * ((j.val + 1).choose r * t ^ r) := by
  classical
  let V (b : IndependentOrder.Block c) := Fin (b.1.val + 1) × Fin t
  let B := {S : Finset (IndependentOrder.Vertex c t) //
    S.card = r ∧ IndependentOrder.independent (IndependentOrder.graph c t) S}
  let L (b : IndependentOrder.Block c) :=
    {T : Finset (V b) // T.card = r ∧ IndependentOrder.localOK T}
  let build (p : Σ b, L b) : B :=
    ⟨p.2.val.map (IndependentOrder.fiber V p.1),
      by rw [card_map, p.2.property.1], (IndependentOrder.fiber_ok _ _).mpr p.2.property.2⟩
  have hbi : Function.Bijective build := by
    constructor
    · rintro ⟨b,s⟩ ⟨d,q⟩ h
      have hh : s.val.map (IndependentOrder.fiber V b) =
          q.val.map (IndependentOrder.fiber V d) := congrArg Subtype.val h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.val.card by rw [s.property.1]; exact hr)
      have hmem : IndependentOrder.fiber V b x ∈ q.val.map (IndependentOrder.fiber V d) :=
        hh ▸ mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,_,hy⟩ := mem_map.mp hmem
      have hbd : d = b := congrArg Sigma.fst hy
      subst d
      have heq : s = q := Subtype.ext (map_inj.mp hh)
      subst q
      rfl
    · intro s
      have hne : s.val.Nonempty := card_pos.mp (show 0 < s.val.card by rw [s.property.1]; exact hr)
      obtain ⟨b,T,hT⟩ := IndependentOrder.independent_decompose s.property.2 hne
      have hTcard : T.card = r := by rw [← card_map (IndependentOrder.fiber V b) (s := T), hT, s.property.1]
      refine ⟨⟨b,⟨T,hTcard,?_⟩⟩, Subtype.ext hT⟩
      apply (IndependentOrder.fiber_ok b T).mp
      rw [hT]
      exact s.property.2
  have hcard := Nat.card_congr (Equiv.ofBijective build hbi)
  change Nat.card B = _
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_sigma]
  have hL (b : IndependentOrder.Block c) : Fintype.card (L b) =
      (b.1.val + 1).choose r * t ^ r :=
    Nat.card_eq_fintype_card.symm.trans (IndependentOrder.local_count _ _ _)
  simp [hL, sum_const, Nat.mul_comm]

private theorem IndependentOrder.graph_bound {m : ℕ}
    (c : Fin (m + 1) → ℕ) (t : ℕ) (S : Finset (IndependentOrder.Vertex c t))
    (hS : IndependentOrder.independent (IndependentOrder.graph c t) S) :
    S.card ≤ m + 1 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨b,T,hT⟩ := IndependentOrder.independent_decompose hS hne
    have hOK : IndependentOrder.localOK T := (IndependentOrder.fiber_ok _ _).mp (hT.symm ▸ hS)
    have hinj : Set.InjOn Prod.fst (↑T : Set _) := fun _ hx _ hy h => hOK _ hx _ hy h
    rw [← hT, card_map, ← card_image_of_injOn hinj]
    exact (card_le_univ _).trans (by have hb := b.1.isLt; simp; omega)
  · simp [not_nonempty_iff_eq_empty.mp hne]

private def IndependentOrder.width (m : ℕ) : ℕ := (m + 1)^2 * 2^(m + 1) + 1

private def IndependentOrder.copies {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) : ℕ :=
  ((π.symm j).val + 1) * IndependentOrder.width m ^ (m - j.val)

-- The blocks of the desired size give the leading term. Larger blocks contribute less than one interval.
private theorem IndependentOrder.interval {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (j : Fin (m + 1)) :
    let t := IndependentOrder.width m
    let rank := (π.symm j).val + 1
    let number := IndependentOrder.count (IndependentOrder.graph (IndependentOrder.copies π) t) (j.val + 1)
    rank * t^(m+1) ≤ number ∧ number < (rank + 1) * t^(m+1) := by
  classical
  let t := IndependentOrder.width m
  let rank := (π.symm j).val + 1
  let F (k : Fin (m + 1)) :=
    IndependentOrder.copies π k * ((k.val + 1).choose (j.val + 1) * t ^ (j.val + 1))
  change rank * t ^ (m+1) ≤ _ ∧ _ < (rank+1) * t ^ (m+1)
  rw [IndependentOrder.graph_count _ _ _ (by omega)]
  change rank * t^(m+1) ≤ ∑ k, F k ∧ ∑ k, F k < (rank+1) * t^(m+1)
  have hdiag : F j = rank * t^(m+1) := by
    have hj := j.isLt
    simp only [F, IndependentOrder.copies, Nat.choose_self, one_mul]
    rw [Nat.mul_assoc, ← Nat.pow_add, show m - j.val + (j.val+1) = m+1 by omega]
  have ht : 0 < t := by simp [t, IndependentOrder.width]
  have hterm (k : Fin (m+1)) (hk : k ∈ (univ : Finset _).erase j) :
      F k ≤ (m+1) * 2^(m+1) * t^m := by
    have hneq : k ≠ j := (mem_erase.mp hk).1
    have hval : k.val ≠ j.val := fun h => hneq (Fin.ext h)
    by_cases hless : k.val < j.val
    · simp [F, Nat.choose_eq_zero_of_lt (show k.val + 1 < j.val + 1 by omega)]
    · have hpow : m - k.val + (j.val + 1) ≤ m := by
        have hklt := k.isLt
        omega
      have hrank : (π.symm k).val + 1 ≤ m + 1 := (π.symm k).isLt
      have hchoose : (k.val + 1).choose (j.val + 1) ≤ 2^(m+1) :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) k.isLt)
      change ((π.symm k).val + 1) * t^(m-k.val) *
        ((k.val+1).choose (j.val+1) * t^(j.val+1)) ≤ _
      calc
        _ = ((π.symm k).val + 1) * (k.val+1).choose (j.val+1) *
              t^(m-k.val+(j.val+1)) := by rw [Nat.pow_add t (m-k.val) (j.val+1)]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hrank hchoose) (Nat.pow_le_pow_right ht hpow)
  have hsum : (∑ k ∈ (univ : Finset (Fin (m+1))).erase j, F k) ≤
      (m+1)^2 * 2^(m+1) * t^m := by
    calc
      _ ≤ ∑ _k ∈ (univ : Finset (Fin (m+1))).erase j, (m+1) * 2^(m+1) * t^m :=
        sum_le_sum hterm
      _ ≤ _ := by
        have hc : ((univ : Finset (Fin (m+1))).erase j).card ≤ m+1 := by
          simp
        rw [sum_const, nsmul_eq_mul]
        calc
          _ ≤ (m+1) * ((m+1) * 2^(m+1) * t^m) := Nat.mul_le_mul_right _ hc
          _ = _ := by ring
  have hstrict : (m+1)^2 * 2^(m+1) * t^m < t^(m+1) := by
    rw [pow_succ t m, Nat.mul_comm (t^m) t]
    exact Nat.mul_lt_mul_of_pos_right (by simp [t, IndependentOrder.width]) (Nat.pow_pos ht)
  have hsplit := sum_erase_add (univ : Finset (Fin (m+1))) F (mem_univ j)
  rw [hdiag] at hsplit
  rw [← hsplit, Nat.add_mul rank 1, one_mul]
  omega

private theorem IndependentOrder.relabel {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (G : SimpleGraph V) (r : ℕ) :
    IndependentOrder.count (G.comap e) r = IndependentOrder.count G r := by
  classical
  apply Nat.card_congr
  refine e.finsetCongr.subtypeEquiv ?_
  intro S
  constructor
  · rintro ⟨hs,hi⟩
    refine ⟨by simpa using hs, ?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hi u hu v hv
  · rintro ⟨hs,hi⟩
    refine ⟨by simpa using hs, ?_⟩
    intro u hu v hv
    exact hi _ (mem_map.mpr ⟨u,hu,rfl⟩) _ (mem_map.mpr ⟨v,hv,rfl⟩)

private theorem IndependentOrder.has_graph {m : ℕ} (π : Equiv.Perm (Fin (m+1))) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IndependentOrder.realizes π G := by
  classical
  let t := IndependentOrder.width m
  let c := IndependentOrder.copies π
  let V := IndependentOrder.Vertex c t
  let G := IndependentOrder.graph c t
  let n := Nat.card V
  let e : Fin n ≃ V := (Finite.equivFinOfCardEq (rfl : Nat.card V = n)).symm
  let H := G.comap e
  let j : Fin (m+1) := Fin.last m
  obtain ⟨b, hb⟩ : ∃ b : Fin (c j), b.val = 0 := by
    have ht : 0 < t := by simp [t, IndependentOrder.width]
    exact ⟨⟨0, Nat.mul_pos (by omega) (Nat.pow_pos ht)⟩,rfl⟩
  have ht0 : 0 < t := by simp [t, IndependentOrder.width]
  let b₀ : IndependentOrder.Block c := ⟨j,b⟩
  let emb : Fin (m+1) ↪ V := ⟨fun v => ⟨b₀,v,⟨0,ht0⟩⟩, by
    intro u v huv
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj huv).2)⟩
  have hfull : IndependentOrder.independent G (univ.map emb) := by
    intro x hx y hy ha
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hy
    exact ha.2.elim (fun h => h rfl) (fun h => ha.1 (congrArg emb (Fin.ext h)))
  refine ⟨n,H,⟨(univ.map emb).map e.symm.toEmbedding, by simp, ?_⟩, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    simpa [H, SimpleGraph.comap] using hfull x hx y hy
  · intro S hS
    apply (IndependentOrder.graph_bound c t (S.map e.toEmbedding) ?_).trans' (by simp)
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hS u hu v hv
  · intro i j hij
    rw [IndependentOrder.relabel, IndependentOrder.relabel]
    rcases lt_or_eq_of_le hij with hlt | heq
    · have hi := (IndependentOrder.interval π (π i)).2
      have hj := (IndependentOrder.interval π (π j)).1
      simp only [Equiv.symm_apply_apply] at hi hj
      exact hi.le.trans ((Nat.mul_le_mul_right _ (by omega : i.val+1+1 ≤ j.val+1)).trans hj)
    · rw [heq]

private abbrev IndependentOrder.AdjacencyTable (n : ℕ) :=
  {a : Fin n → Fin n → Bool // (∀ u v, a u v = a v u) ∧ (∀ u, ¬ a u u)}

private def IndependentOrder.independentSets {n : ℕ}
    (a : IndependentOrder.AdjacencyTable n) (r : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ a.val u v)

private theorem IndependentOrder.count_table {n : ℕ}
    (a : IndependentOrder.AdjacencyTable n) (r : ℕ) :
    (IndependentOrder.independentSets a r).card = IndependentOrder.count (SimpleGraph.mk' a) r := by
  classical
  have hmem (S : Finset (Fin n)) : S ∈ IndependentOrder.independentSets a r ↔
      S.card = r ∧ IndependentOrder.independent (SimpleGraph.mk' a) S := by
    simp [IndependentOrder.independentSets, IndependentOrder.independent, SimpleGraph.mk',
      mem_powersetCard]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun S => ⟨S, (hmem _).mp S.property⟩
      invFun := fun S => ⟨S, (hmem _).mpr S.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def IndependentOrder.realizesTable {n m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (a : IndependentOrder.AdjacencyTable n) : Prop :=
  (IndependentOrder.independentSets a (m+1)).Nonempty ∧
  (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, ¬ a.val u v) → S.card ≤ m+1) ∧
  (∀ i j : Fin (m+1), i ≤ j →
    (IndependentOrder.independentSets a ((π i).val+1)).card ≤
      (IndependentOrder.independentSets a ((π j).val+1)).card)

private instance {n m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (a : IndependentOrder.AdjacencyTable n) :
    Decidable (IndependentOrder.realizesTable π a) := by
  unfold IndependentOrder.realizesTable
  infer_instance

private theorem IndependentOrder.realizes_table {n m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (a : IndependentOrder.AdjacencyTable n) :
    IndependentOrder.realizesTable π a ↔ IndependentOrder.realizes π (SimpleGraph.mk' a) := by
  unfold IndependentOrder.realizesTable IndependentOrder.realizes
  simp only [IndependentOrder.count_table]
  have hn : (IndependentOrder.independentSets a (m+1)).Nonempty ↔
      ∃ S : Finset (Fin n), S.card = m+1 ∧ IndependentOrder.independent (SimpleGraph.mk' a) S := by
    simp [Finset.Nonempty, IndependentOrder.independentSets, IndependentOrder.independent,
      SimpleGraph.mk', mem_powersetCard, and_comm]
  rw [hn]
  rfl

private theorem IndependentOrder.mk'_surjective (n : ℕ) :
    Function.Surjective (SimpleGraph.mk' (V := Fin n)) := by
  classical
  intro G
  let a (u v : Fin n) := decide (G.Adj u v)
  refine ⟨⟨a, ?_, ?_⟩, ?_⟩
  · intro u v
    simp only [a]
    exact congrArg (fun p => decide p) (propext ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)
  · intro u
    simp [a]
  · ext u v
    simp [a, SimpleGraph.mk']

private theorem IndependentOrder.has_table (m : ℕ) (π : Equiv.Perm (Fin (m + 1))) :
    ∃ n, ∃ a : IndependentOrder.AdjacencyTable n, IndependentOrder.realizesTable π a := by
  obtain ⟨n,G,hG⟩ := IndependentOrder.has_graph π
  obtain ⟨a,rfl⟩ := IndependentOrder.mk'_surjective n G
  exact ⟨n,a,(IndependentOrder.realizes_table π a).mpr hG⟩

-- The finite adjacency tables make the increasing search executable.
private def IndependentOrder.minimum (m : ℕ) (π : Equiv.Perm (Fin (m + 1))) : ℕ :=
  Nat.find (IndependentOrder.has_table m π)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨IndependentOrder.minimum, ?_⟩
  intro m π
  obtain ⟨a, ha⟩ := Nat.find_spec (IndependentOrder.has_table m π)
  refine ⟨⟨SimpleGraph.mk' a, (IndependentOrder.realizes_table π a).mp ha⟩, ?_⟩
  intro n G hG
  obtain ⟨a,rfl⟩ := IndependentOrder.mk'_surjective n G
  exact Nat.find_min' (IndependentOrder.has_table m π)
    ⟨a,(IndependentOrder.realizes_table π a).mpr hG⟩
