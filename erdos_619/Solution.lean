/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 619

*References:*
- [erdosproblems.com/619](https://www.erdosproblems.com/619)
- [EGR98] Erdős, Paul and Gyárfás, András and Ruszinkó, Miklós, *How to decrease the
  diameter of triangle-free graphs*. Combinatorica **18** (1998), 493-501.
- [Er99] Erdős, Paul, *A selection of problems and results in combinatorics*.
  Combin. Probab. Comput. **8** (1999), 1-6.
-/

@[expose] public section

open SimpleGraph

namespace Erdos619

/--
For a graph $G$, `minNewEdges r G` is the smallest number of edges that need to be added
to $G$ so that it has diameter at most $r$, while preserving the property of being
triangle-free. Erdős, Gyárfás and Ruszinkó denote this quantity by $h_r(G)$ in [EGR98].

Adding edges is formalised as passing to a supergraph `H ≥ G` on the same vertex set, the
number of added edges being the (finite) cardinality of the edge set of `H \ G`. We use
the extended diameter `SimpleGraph.ediam` (valued in `ℕ∞`) so that disconnected
supergraphs, which have infinite diameter, do not qualify. If no triangle-free supergraph
of `G` of diameter at most `r` exists, then `minNewEdges r G = 0` by the `Nat.sInf`
convention on the empty set; `erdos_619.variants.add_edges_diam_three` shows this
degenerate case does not occur for connected triangle-free `G` when `3 ≤ r`.
-/

noncomputable def minNewEdges {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : SimpleGraph V,
    G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}

/--
Erdős, Gyárfás and Ruszinkó [EGR98]: there is a constant $c > 0$ such that for every
$n$ there exist connected triangle-free graphs $G$ on $n$ vertices with
$h_3(G) \geq n - c$.
-/
theorem erdos_619.variants.h_three_lower :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 0 < n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.Connected ∧ G.CliqueFree 3 ∧
        (n : ℝ) - c ≤ minNewEdges 3 G := by
  classical
  refine ⟨500, by norm_num, ?_⟩
  rintro (_ | n) hn
  · omega
  let V := Fin (n + 1)
  let G : SimpleGraph V :=
    { Adj := fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      symm := by
        repeat' apply Std.Symm.mk
        intro i j h
        change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
        rcases h with hij | hji
        · exact Or.inr hij
        · exact Or.inl hji
      loopless := by
        repeat' apply Std.Irrefl.mk
        intro i h
        change i.val + 1 = i.val ∨ i.val + 1 = i.val at h
        omega }
  let B : SimpleGraph V :=
    { Adj := fun i j => i.val % 2 ≠ j.val % 2
      symm := by
        repeat' apply Std.Symm.mk
        intro i j h
        change i.val % 2 ≠ j.val % 2 at h
        exact Ne.symm h
      loopless := by
        repeat' apply Std.Irrefl.mk
        intro i h
        exact h rfl }
  have hGB : G ≤ B := by
    intro i j h
    change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
    change i.val % 2 ≠ j.val % 2
    omega
  have tri (J : SimpleGraph V) (hJ : J ≤ B) : J.CliqueFree 3 := by
    intro s hs
    let f (x : s) : Fin 2 := ⟨x.val.val % 2, Nat.mod_lt _ (by decide)⟩
    have hi : Function.Injective f := by
      intro a b e
      by_contra h
      have hab : (a : V) ≠ (b : V) := fun he => h (Subtype.ext he)
      have hadj : J.Adj (a : V) (b : V) := hs.isClique a.property b.property hab
      have hne : a.val.val % 2 ≠ b.val.val % 2 := hJ hadj
      exact hne (congrArg Fin.val e)
    have hc : s.card ≤ 2 := by simpa using Fintype.card_le_of_injective f hi
    have hs₃ := hs.card_eq
    omega
  have conn : G.Connected := by
    have reach (i : Fin (n + 1)) : G.Reachable 0 i := by
      induction i using Fin.induction with
      | zero => exact ⟨.nil⟩
      | succ i ih =>
        have hstep : G.Adj i.castSucc i.succ := Or.inl rfl
        exact ih.trans hstep.reachable
    have hp : G.Preconnected := by
      intro i j
      exact (reach i).symm.trans (reach j)
    have hne : Nonempty V := inferInstance
    constructor <;> assumption
  refine ⟨V, inferInstance, G, Fintype.card_fin _, conn, tri G hGB, ?_⟩
  have diamB : B.ediam ≤ 3 := by
    change (⨆ i : V, ⨆ j : V, B.edist i j) ≤ 3
    apply iSup_le
    intro i
    apply iSup_le
    intro j
    have small (p : B.Walk i j) (hp : p.length ≤ 3) : B.edist i j ≤ 3 := by
      calc
        B.edist i j ≤ (p.length : ℕ∞) :=
          iInf_le (fun w : B.Walk i j => (w.length : ℕ∞)) p
        _ ≤ ((3 : ℕ) : ℕ∞) := by exact_mod_cast hp
    by_cases e : i = j
    · subst j
      exact small .nil (by simp)
    by_cases h : B.Adj i j
    · exact small (.cons h .nil) (by norm_num [SimpleGraph.Walk.length])
    have hn' : 1 < n + 1 := by
      have hv : i.val ≠ j.val := fun he => e (Fin.ext he)
      have hi : i.val < n + 1 := i.isLt
      have hj : j.val < n + 1 := j.isLt
      omega
    let k : V := ⟨1 - i.val % 2, by omega⟩
    change ¬ (i.val % 2 ≠ j.val % 2) at h
    have hik : B.Adj i k := by
      change i.val % 2 ≠ (1 - i.val % 2) % 2
      omega
    have hkj : B.Adj k j := by
      change (1 - i.val % 2) % 2 ≠ j.val % 2
      omega
    exact small (.cons hik (.cons hkj .nil)) (by norm_num [SimpleGraph.Walk.length])
  let K : Set ℕ := {k | ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
    H.ediam ≤ 3 ∧ (H \ G).edgeSet.ncard = k}
  have hK : K.Nonempty := ⟨_, B, hGB, tri B le_rfl, diamB, rfl⟩
  have hm : minNewEdges 3 G ∈ K := Nat.sInf_mem hK
  obtain ⟨H, _, _, diam, he⟩ := hm
  let F := H \ G
  let D (x : V) := F.neighborFinset x
  let P (x : V) := Finset.univ.filter (fun y => x = y ∨ G.Adj x y)
  let N (x : V) := P x ∪ D x
  have memP (x y : V) : y ∈ P x ↔ x = y ∨ G.Adj x y := by simp [P]
  have memD (x y : V) : y ∈ D x ↔ F.Adj x y := by simp [D]
  have cardP (x : V) : (P x).card ≤ 3 := by
    have sub : (P x).image (fun y => y.val) ⊆ Finset.Icc (x.val - 1) (x.val + 1) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.mem_Icc.mpr
      rcases (memP x z).mp hz with rfl | hz
      · constructor <;> omega
      · change x.val + 1 = z.val ∨ z.val + 1 = x.val at hz
        constructor <;> omega
    have hi : Function.Injective (fun y : V => y.val) := by
      intro a b hab
      exact Fin.ext hab
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hi, Nat.card_Icc] at hc
    omega
  have selfN (x : V) : x ∈ N x := Finset.mem_union_left _ ((memP x x).2 (.inl rfl))
  have adjN {x y : V} (h : H.Adj x y) : y ∈ N x := by
    by_cases hg : G.Adj x y
    · exact Finset.mem_union_left _ ((memP x y).2 (.inr hg))
    · exact Finset.mem_union_right _ ((memD x y).2 ⟨h, hg⟩)
  have link (x y : V) : ∃ a ∈ N x, ∃ b ∈ N y, b ∈ N a := by
    have hw : ∃ p : H.Walk x y, p.length ≤ 3 := by
      by_contra! h
      have h₄ : (4 : ℕ∞) ≤ H.edist x y := by
        change ((4 : ℕ) : ℕ∞) ≤ ⨅ p : H.Walk x y, (p.length : ℕ∞)
        apply le_iInf
        intro p
        exact_mod_cast (show 4 ≤ p.length from h p)
      have hd : H.edist x y ≤ H.ediam := by
        change H.edist x y ≤ ⨆ u : V, ⨆ v : V, H.edist u v
        exact le_iSup_of_le x (le_iSup_of_le y le_rfl)
      have bad : ((4 : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) := h₄.trans (hd.trans diam)
      have : (4 : ℕ) ≤ 3 := by exact_mod_cast bad
      omega
    obtain ⟨p, hp⟩ := hw
    cases p with
    | nil => exact ⟨_, selfN _, _, selfN _, selfN _⟩
    | cons h p =>
      cases p with
      | nil => exact ⟨_, selfN _, _, selfN _, adjN h⟩
      | cons h' p =>
        cases p with
        | nil => exact ⟨_, adjN h, _, selfN _, adjN h'⟩
        | cons h'' p =>
          cases p with
          | nil => exact ⟨_, adjN h, _, adjN h''.symm, adjN h'⟩
          | cons _ p => simp [SimpleGraph.Walk.length] at hp <;> omega
  let good (s : Finset V) := (∀ x ∈ s, (D x).card ≤ 1) ∧ (s : Set V).PairwiseDisjoint N
  let choices := (Finset.univ : Finset (Finset V)).filter good
  have hchoices : choices.Nonempty :=
    ⟨∅, by simp [choices, good, Set.PairwiseDisjoint, Set.Pairwise]⟩
  obtain ⟨S, hS, hmax⟩ := choices.exists_max_image (fun s => s.card) hchoices
  have hs : good S := (Finset.mem_filter.mp hS).2
  let U := S.biUnion N
  let W := U.biUnion P
  let q (x : V) := (D x ∩ U).card
  have meet (x : V) (hx : (D x).card ≤ 1) : ∃ y ∈ N x, y ∈ U := by
    by_contra no
    have dj (z : V) (hz : z ∈ S) : Disjoint (N x) (N z) := by
      apply Finset.disjoint_left.mpr
      intro y hy hyz
      exact no ⟨y, hy, Finset.mem_biUnion.mpr ⟨z, hz, hyz⟩⟩
    have hnS : x ∉ S := fun h => no ⟨x, selfN x, Finset.mem_biUnion.mpr ⟨x, h, selfN x⟩⟩
    have hg : good (insert x S) := by
      constructor
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · exact hs.1 _ hz
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hix | hiS
        · subst i
          rcases Finset.mem_insert.mp hj with hjx | hjS
          · subst j
            exact False.elim (hij rfl)
          · exact dj j hjS
        · rcases Finset.mem_insert.mp hj with hjx | hjS
          · subst j
            exact (dj i hiS).symm
          · exact hs.2 hiS hjS hij
    have hle : (insert x S).card ≤ S.card :=
      hmax (insert x S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
    have hcard : (insert x S).card = S.card + 1 := by simp [hnS]
    omega
  have cap (s : Finset V) (f : V → Finset V) (k : ℕ) (hk : ∀ x ∈ s, (f x).card ≤ k) :
      (s.biUnion f).card ≤ s.card * k := calc
    _ ≤ ∑ x ∈ s, (f x).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, k := Finset.sum_le_sum hk
    _ = _ := by simp
  have hU : U.card ≤ S.card * 4 := by
    apply cap S N 4
    intro x hx
    calc
      (N x).card ≤ (P x).card + (D x).card := Finset.card_union_le _ _
      _ ≤ 4 := by
        have hp := cardP x
        have hd := hs.1 x hx
        omega
  have hW : W.card ≤ U.card * 3 := cap U P 3 fun x _ => cardP x
  have per (x : V) : S.card ≤ ∑ a ∈ N x, (3 + q a) := by
    let T := (N x).biUnion (fun a => N a ∩ U)
    have witness (y : S) : ∃ b : T, (b : V) ∈ N y := by
      obtain ⟨a, ha, b, hb, hab⟩ := link x y
      have hu : b ∈ U := Finset.mem_biUnion.mpr ⟨y, y.property, hb⟩
      exact ⟨⟨b, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_inter.mpr ⟨hab, hu⟩⟩⟩, hb⟩
    choose f hf using witness
    have hi : Function.Injective f := by
      intro i j e
      by_contra h
      have hij : (i : V) ≠ (j : V) := fun he => h (Subtype.ext he)
      have hj : (f i : V) ∈ N j := by simpa only [e] using hf j
      exact Finset.disjoint_left.mp (hs.2 i.property j.property hij) (hf i) hj
    calc
      S.card ≤ T.card := by simpa using Fintype.card_le_of_injective f hi
      _ ≤ ∑ a ∈ N x, (N a ∩ U).card := by apply Finset.card_biUnion_le
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have sub : N a ∩ U ⊆ P a ∪ (D a ∩ U) := by
          intro b hb
          obtain ⟨hbN, hbU⟩ := Finset.mem_inter.mp hb
          rcases Finset.mem_union.mp hbN with hp | hd
          · exact Finset.mem_union_left _ hp
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hd, hbU⟩)
        exact (Finset.card_le_card sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (cardP a) _))
  have dense : S.card * S.card ≤ 3 * U.card + ∑ x ∈ U, q x := calc
    _ = ∑ _x ∈ S, S.card := by simp
    _ ≤ ∑ x ∈ S, ∑ a ∈ N x, (3 + q a) := Finset.sum_le_sum fun x _ => per x
    _ = ∑ a ∈ U, (3 + q a) := by
      symm
      apply Finset.sum_biUnion
      intro i hi j hj hij
      exact hs.2 hi hj hij
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  have count (s : Finset V) (x : V) :
      (∑ y ∈ s, (if F.Adj x y then 1 else 0 : ℕ)) = (D x ∩ s).card := by
    rw [← Finset.sum_filter]
    have e : s.filter (F.Adj x) = D x ∩ s := by
      ext y
      simp [memD, and_comm]
    simp [e]
  have balance : (∑ x, q x) = ∑ y ∈ U, (D y).card := calc
    _ = ∑ x : V, ∑ y ∈ U, (if F.Adj x y then 1 else 0 : ℕ) := by simp only [count, q]
    _ = ∑ y ∈ U, ∑ x : V, (if F.Adj x y then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ∑ x : V, (if F.Adj y x then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxy : F.Adj x y
          · simp only [if_pos hxy, if_pos hxy.symm]
          · have hyx : ¬ F.Adj y x := fun h => hxy h.symm
            simp only [if_neg hxy, if_neg hyx]
        _ = _ := by simpa using count Finset.univ y
  have charge (x : V) :
      2 + (if x ∈ U then q x else 0) + (if x ∈ U then (D x).card else 0) ≤
        (if x ∈ W then 2 else 0) + (D x).card + q x := by
    by_cases hu : x ∈ U
    · have hw : x ∈ W := Finset.mem_biUnion.mpr ⟨x, hu, (memP x x).2 (.inl rfl)⟩
      simp only [if_pos hu, if_pos hw] <;> omega
    by_cases hw : x ∈ W
    · simp [hu, hw] <;> omega
    simp only [if_neg hu, if_neg hw, Nat.add_zero, Nat.zero_add]
    by_cases hd : (D x).card ≤ 1
    · obtain ⟨y, hy, hyU⟩ := meet x hd
      have hp : y ∉ P x := by
        intro hyP
        apply hw
        apply Finset.mem_biUnion.mpr
        refine ⟨y, hyU, (memP y x).2 ?_⟩
        rcases (memP x y).1 hyP with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hdy : y ∈ D x := (Finset.mem_union.mp hy).resolve_left hp
      have h₁ : 0 < (D x).card := Finset.card_pos.mpr ⟨y, hdy⟩
      have h₂ : 0 < q x := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hdy, hyU⟩⟩
      omega
    · omega
  have mask (s : Finset V) (f : V → ℕ) :
      (∑ x : V, if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
    have hfilter : Finset.univ.filter (fun x : V => x ∈ s) = s := by
      ext x
      simp
    rw [← Finset.sum_filter, hfilter]
  have cost :
      Fintype.card V * 2 + (∑ x ∈ U, q x) + (∑ x ∈ U, (D x).card) ≤
        W.card * 2 + (∑ x : V, (D x).card) + (∑ x : V, q x) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun x _ => charge x
    simp only [Finset.sum_add_distrib, mask, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    simpa [Nat.mul_comm] using hsum
  have hc : F.edgeFinset.card = minNewEdges 3 G := calc
    _ = (↑F.edgeFinset : Set (Sym2 V)).ncard := by simp only [Set.ncard_coe_finset]
    _ = F.edgeSet.ncard := congrArg Set.ncard (by ext e <;> simp)
    _ = _ := he
  have degreeSum : (∑ x, (D x).card) = 2 * minNewEdges 3 G := calc
    _ = ∑ x, F.degree x := by simp [D]
    _ = 2 * F.edgeFinset.card := by
      refine F.sum_degrees_eq_twice_card_edges.trans ?_
      exact congrArg (fun t : Fintype F.edgeSet =>
        2 * (@SimpleGraph.edgeFinset V F t).card) (Subsingleton.elim _ _)
    _ = _ := by rw [hc]
  rw [balance, degreeSum] at cost
  have bound : Fintype.card V ≤ minNewEdges 3 G + 500 := by
    by_cases ht : S.card ≤ 36
    · have hw : W.card ≤ 432 := by omega
      have hq : 0 ≤ ∑ x ∈ U, q x := Nat.zero_le _
      omega
    · have sq := Nat.mul_le_mul_right S.card (show 36 ≤ S.card by omega)
      have hw : 2 * W.card ≤ ∑ x ∈ U, q x := by omega
      omega
  have hnat : n + 1 ≤ minNewEdges 3 G + 500 := by simpa [V] using bound
  apply sub_le_iff_le_add.mpr
  exact_mod_cast hnat

/-
## Sanity checks
-/

/-- A triangle-free graph that already has diameter at most `r` needs no new edges. -/
theorem erdos_619.test.minNewEdges_eq_zero {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (hdiam : G.ediam ≤ r) :
    minNewEdges r G = 0 :=
  Nat.sInf_eq_zero.mpr <| Or.inl ⟨G, le_rfl, hG, hdiam, by simp⟩

/-- The graph with a single vertex is triangle-free and has diameter `0`, so it needs no
new edges to reach diameter at most `4`. -/
theorem erdos_619.test.minNewEdges_singleton :
    minNewEdges 4 (⊥ : SimpleGraph (Fin 1)) = 0 :=
  erdos_619.test.minNewEdges_eq_zero (cliqueFree_bot (by norm_num))
    (by simp [ediam_eq_zero_of_subsingleton])

end Erdos619
