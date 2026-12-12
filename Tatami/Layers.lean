module

public import Tatami.Bridge

/-!
# Counting across diagonal layers

The cells of layer p satisfy x + y = p + 1. The number of crossing
dominoes satisfies a one-step balance law. Counting monomers from each
end then confines empty interfaces to the corner strips.
-/

@[expose] public section

namespace Tatami.Layers
open Tatami.Diagonal Tatami.Diagonal.Arrow Tatami.Bridge Finset

variable {w n : ℕ} (B : Board w n) {p : ℤ}

def layer (w n : ℕ) (p : ℤ) : Finset (ℕ × ℕ) :=
  ((Icc 1 w) ×ˢ (Icc 1 n)).filter (fun z => (z.1 : ℤ) + z.2 = p+1)

def outgoing (p : ℤ) : Finset (ℕ × ℕ) :=
  (layer w n p).filter (fun z => B.arr z.1 z.2 = east ∨ B.arr z.1 z.2 = north)

def incoming (p : ℤ) : Finset (ℕ × ℕ) :=
  (layer w n p).filter (fun z => B.arr z.1 z.2 = west ∨ B.arr z.1 z.2 = south)

def lone (p : ℤ) : Finset (ℕ × ℕ) :=
  (layer w n p).filter (fun z => B.arr z.1 z.2 = single)

def count (p : ℤ) : ℕ := (outgoing B p).card
def mono (p : ℤ) : ℕ := (lone B p).card

/-- Both direction restrictions hold exactly when there is no crossing. -/
def Empty (p : ℤ) : Prop := Horizontal B p ∧ Vertical B p

lemma mem_layer {x y : ℕ} :
    (x,y) ∈ layer w n p ↔ Inside w n x y ∧ (x:ℤ) + y = p+1 := by
  simp [layer, Inside, and_assoc]

lemma mem_outgoing {x y : ℕ} : (x,y) ∈ outgoing B p ↔
    Inside w n x y ∧ (x:ℤ) + y = p+1 ∧ (B.arr x y = east ∨ B.arr x y = north) := by
  simp [outgoing, mem_layer, and_assoc]

lemma mem_incoming {x y : ℕ} : (x,y) ∈ incoming B p ↔
    Inside w n x y ∧ (x:ℤ) + y = p+1 ∧ (B.arr x y = west ∨ B.arr x y = south) := by
  simp [incoming, mem_layer, and_assoc]

lemma mem_lone {x y : ℕ} : (x,y) ∈ lone B p ↔
    Inside w n x y ∧ (x:ℤ) + y = p+1 ∧ B.arr x y = single := by
  simp [lone, mem_layer, and_assoc]

theorem empty_iff_count : Empty B p ↔ count B p = 0 := by
  rw [count, card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨h,v⟩ ⟨x,y⟩ ha
    obtain ⟨hi,hs,he|hn⟩ := (mem_outgoing B).mp ha
    · exact v x y hi hs he
    · exact h x y hi hs hn
  · intro h
    exact ⟨fun x y hi hs hn => h (x,y) ((mem_outgoing B).mpr ⟨hi,hs,.inr hn⟩),
      fun x y hi hs he => h (x,y) ((mem_outgoing B).mpr ⟨hi,hs,.inl he⟩)⟩

theorem count_zero : count B 0 = 0 := by
  rw [← empty_iff_count]
  constructor <;> intro x y hi hs <;> unfold Inside at hi <;> omega

theorem count_last : count B ((w:ℤ)+n-1) = 0 := by
  rw [← empty_iff_count]
  constructor
  · intro x y hi hs hn
    have := (B.up _ _ hi hn).1
    unfold Inside at hi; omega
  · intro x y hi hs he
    have := (B.right _ _ hi he).1
    unfold Inside at hi; omega

theorem mono_le : mono B p ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨x,y⟩ hx ⟨i,j⟩ hi
  obtain ⟨c,hs,a⟩ := (mem_lone B).mp hx
  obtain ⟨d,ht,b⟩ := (mem_lone B).mp hi
  exact Prod.ext (unique_single B c d (by omega) a b).1
                 (unique_single B c d (by omega) a b).2

theorem layer_size (hw : n ≤ w) :
    ((layer w n p).card : ℤ) = max 0 (min p (min (n:ℤ) ((w:ℤ)+n-p))) := by
  have size : (layer w n p).card = (Icc (max 1 (p+1-n)) (min (w:ℤ) p)).card := by
    refine card_bij (fun z _ => (z.1:ℤ)) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      rw [mem_layer] at h
      rw [mem_Icc]
      simp only
      unfold Inside at h; omega
    · rintro ⟨x,y⟩ h ⟨i,j⟩ h' e
      rw [mem_layer] at h h'
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · intro x hx
      rw [mem_Icc] at hx
      refine ⟨(x.toNat,(p+1-x).toNat), mem_layer.mpr ?_, ?_⟩
      · unfold Inside; omega
      · simp only; omega
  rw [size, Int.card_Icc]
  omega

/-- Matching the two arrows of each domino identifies two finite sets. -/
theorem card_incoming : (incoming B p).card = count B (p-1) := by
  let pred (z : ℕ × ℕ) :=
    if B.arr z.1 z.2 = west then (z.1-1,z.2) else (z.1,z.2-1)
  let succ (z : ℕ × ℕ) :=
    if B.arr z.1 z.2 = east then (z.1+1,z.2) else (z.1,z.2+1)
  refine card_bij' (fun z _ => pred z) (fun z _ => succ z) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hi,hs,a|a⟩ := (mem_incoming B).mp h
    · obtain ⟨hx,b⟩ := B.left _ _ hi a
      simp only [pred,a,ite_true,mem_outgoing]
      exact ⟨by unfold Inside at *; omega, by omega, .inl b⟩
    · obtain ⟨hy,b⟩ := B.down _ _ hi a
      simp [pred,a,mem_outgoing,b]
      unfold Inside at hi ⊢; omega
  · rintro ⟨x,y⟩ h
    obtain ⟨hi,hs,a|a⟩ := (mem_outgoing B).mp h
    · obtain ⟨hx,b⟩ := B.right _ _ hi a
      simp only [succ,a,ite_true,mem_incoming]
      exact ⟨by unfold Inside at *; omega, by omega, .inl b⟩
    · obtain ⟨hy,b⟩ := B.up _ _ hi a
      simp [succ,a,mem_incoming,b]
      unfold Inside at hi ⊢; omega
  · rintro ⟨x,y⟩ h
    obtain ⟨hi,hs,a|a⟩ := (mem_incoming B).mp h
    · obtain ⟨hx,b⟩ := B.left _ _ hi a
      simp [pred,succ,a,b]; omega
    · obtain ⟨hy,b⟩ := B.down _ _ hi a
      simp [pred,succ,a,b]; omega
  · rintro ⟨x,y⟩ h
    obtain ⟨hi,hs,a|a⟩ := (mem_outgoing B).mp h
    · obtain ⟨_,b⟩ := B.right _ _ hi a
      simp [pred,succ,a,b]
    · obtain ⟨_,b⟩ := B.up _ _ hi a
      simp [pred,succ,a,b]

theorem balance : count B (p-1) + count B p + mono B p = (layer w n p).card := by
  have h1 : Disjoint (incoming B p) (outgoing B p) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ i o
    obtain ⟨_,_,a|a⟩ := (mem_incoming B).mp i <;>
      simp [mem_outgoing, a] at o
  have h2 : Disjoint (incoming B p ∪ outgoing B p) (lone B p) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ a b
    obtain ⟨_,_,s⟩ := (mem_lone B).mp b
    simp [mem_incoming, mem_outgoing, s] at a
  have cover : (incoming B p ∪ outgoing B p) ∪ lone B p = layer w n p := by
    ext z
    cases z with
    | mk x y =>
      cases a : B.arr x y <;>
        simp [incoming, outgoing, lone, a]
  rw [← card_incoming, count, mono, ← card_union_of_disjoint h1,
    ← card_union_of_disjoint h2, cover]

/-- Monomer count on and before layer p. -/
def leftSum (p : ℤ) : ℕ :=
  ((singles B).filter (fun z => (z.1:ℤ) + z.2 ≤ p+1)).card

theorem left_le : leftSum B p ≤ (singles B).card := card_filter_le _ _

theorem left_step : leftSum B (p-1) + mono B p = leftSum B p := by
  let f := fun z : ℕ × ℕ => (z.1:ℤ) + z.2 ≤ p+1
  let g := fun z : ℕ × ℕ => (z.1:ℤ) + z.2 ≤ p-1+1
  have h : ((singles B).filter f).filter g = (singles B).filter g := by
    ext a
    simp only [mem_filter, f, g]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have q : ((singles B).filter f).filter (fun a => ¬ g a) = lone B p := by
    ext a
    simp only [mem_filter, f, g, singles, lone, layer]
    exact ⟨fun h => ⟨⟨h.1.1.1,by omega⟩,h.1.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1,h.2⟩,by omega⟩,by omega⟩⟩
  have := card_filter_add_card_filter_not (s := (singles B).filter f) g
  rw [h,q] at this
  exact this

/-- In the growing region a layer's crossing count differs from the
domino-only recurrence by at most the number of monomers used so far.
On the plateau, the two reference values are floor and ceiling of n/2. -/
theorem bounds_aux (a s : ℤ → ℕ) (h0 : a 0 = 0)
    (step : ∀ i : ℤ, 1 ≤ i → i ≤ w →
       s (i-1) ≤ s i ∧ (a (i-1):ℤ) + a i + s i = min i (n:ℤ) + s (i-1))
    {p : ℤ} (lo : 0 ≤ p) (hi : p ≤ w) :
    (p ≤ n → ((p+1)/2 - s p ≤ (a p:ℤ) ∧ (a p:ℤ) ≤ (p+1)/2 + s p)) ∧
    ((n:ℤ) ≤ p → ((n:ℤ)/2 - s p ≤ (a p:ℤ) ∧ (a p:ℤ) ≤ ((n:ℤ)+1)/2 + s p)) := by
  by_cases h : p = 0
  · subst p
    rw [h0]
    omega
  have ih := bounds_aux a s h0 step (p := p-1) (by omega) (by omega)
  obtain ⟨mon,rec⟩ := step p (by omega) hi
  by_cases hp : p ≤ n
  · have tighter := ih.1 (by omega)
    omega
  · have tighter := ih.2 (by omega)
    omega
termination_by p.toNat
decreasing_by omega

/-- No empty interface lies in the central band. -/
theorem middle (hw : n ≤ w) (hm : (singles B).card < n-1)
    (lo : (n:ℤ)-1 ≤ p) (hi : p ≤ w) : ¬ Empty B p := by
  intro h
  have emp := (empty_iff_count B).mp h
  let L : ℤ := (w:ℤ)+n
  let a := fun i => count B (L-1-i)
  let s := fun i => (singles B).card - leftSum B (L-1-i)
  have left := bounds_aux (n:=n) (w:=w) (count B) (leftSum B)
    (count_zero B) (by
      intro i il ih
      have bal := balance B (p:=i)
      have step := left_step B (p:=i)
      have size := layer_size hw (p:=i)
      omega) (by omega : 0 ≤ p) hi
  have right := bounds_aux (n:=n) (w:=w) a s
    (by simp [a,L,count_last]) (by
      intro i il ih
      have bal := balance B (p:=L-i)
      have step := left_step B (p:=L-i)
      have size := layer_size hw (p:=L-i)
      have lim := left_le B (p:=L-i)
      dsimp [a,s]
      rw [show L-1-(i-1)=L-i by omega,show L-1-i=L-i-1 by omega]
      unfold L at *
      omega) (by unfold L; omega : 0 ≤ L-1-p) (by unfold L; omega)
  dsimp [a,s] at right
  rw [show L-1-(L-1-p)=p by omega] at right
  have lim := left_le B (p:=p)
  have lower (x : ℤ) (u : ℕ) (hx : (n:ℤ)-1 ≤ x)
      (h : (x ≤ n → (x+1)/2 - u ≤ (count B p:ℤ) ∧ (count B p:ℤ) ≤ (x+1)/2 + u) ∧
       ((n:ℤ) ≤ x → (n:ℤ)/2 - u ≤ (count B p:ℤ) ∧ (count B p:ℤ) ≤ ((n:ℤ)+1)/2 + u)) :
      (n:ℤ)/2 ≤ u := by
    rcases le_total x (n:ℤ) with h'|h'
    · have := (h.1 h').1; omega
    · have := (h.2 h').1; omega
  have l := lower p _ lo left
  have r := lower (L-1-p) _ (by unfold L; omega) right
  omega

/-- An empty interface on the growing side has a single monomer
before it and is preceded by a full layer of outgoing arrows. -/
theorem early_counts (hw : n ≤ w) (lo : 1 ≤ p) (hi : p ≤ n) (empty : Empty B p) :
    mono B p = 1 ∧ count B (p-1) = (layer w n (p-1)).card := by
  have a := (empty_iff_count B).mp empty
  have b := balance B (p:=p)
  have c := layer_size hw (p:=p)
  have d := balance B (p:=p-1)
  have e := layer_size hw (p:=p-1)
  have f := mono_le B (p:=p)
  omega

theorem early (hw : n ≤ w) (lo : 2 ≤ p) (hi : p ≤ n) (empty : Empty B p) :
    Empty B (p-2) := by
  have c := (early_counts B hw (by omega) hi empty).2
  have d := balance B (p:=p-1)
  rw [empty_iff_count,show p-2=p-1-1 by omega]; omega

theorem early_single (hw : n ≤ w) (lo : 1 ≤ p) (hi : p ≤ n) (empty : Empty B p) :
    ∃ x y, Inside w n x y ∧ (x:ℤ)+y=p+1 ∧ B.arr x y = single := by
  have h : 0 < (lone B p).card := by change 0 < mono B p; rw [(early_counts B hw lo hi empty).1]; omega
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp h
  exact ⟨x,y,(mem_lone B).mp h⟩

theorem early_full (hw : n ≤ w) (lo : 1 ≤ p) (hi : p ≤ n) (empty : Empty B p)
    {x y : ℕ} (cell : Inside w n x y) (hs : (x:ℤ)+y=p) :
    B.arr x y = east ∨ B.arr x y = north := by
  have full : outgoing B (p-1) = layer w n (p-1) :=
    eq_of_subset_of_card_le (filter_subset _ _) (early_counts B hw lo hi empty).2.ge
  exact ((mem_outgoing B).mp (by rw [full]; exact mem_layer.mpr ⟨cell,by omega⟩ :
     (x,y) ∈ outgoing B (p-1))).2.2

/-- The mirror of early_counts, using the same balance law backwards. -/
theorem late_counts (hw : n ≤ w) (lo : (w:ℤ)-1 ≤ p) (hi : p ≤ (w:ℤ)+n-2)
    (empty : Empty B p) :
    mono B (p+1) = 1 ∧ count B (p+1) = (layer w n (p+2)).card := by
  have a := (empty_iff_count B).mp empty
  have b := balance B (p:=p+1)
  rw [show p+1-1=p by omega] at b
  have c := layer_size hw (p:=p+1)
  have d := balance B (p:=p+2)
  rw [show p+2-1=p+1 by omega] at d
  have e := layer_size hw (p:=p+2)
  have f := mono_le B (p:=p+1)
  omega

theorem late (hw : n ≤ w) (lo : (w:ℤ)-1 ≤ p) (hi : p ≤ (w:ℤ)+n-3) (empty : Empty B p) :
    Empty B (p+2) := by
  have c := (late_counts B hw lo (by omega) empty).2
  have d := balance B (p:=p+2)
  rw [show p+2-1=p+1 by omega] at d
  rw [empty_iff_count]; omega

theorem late_single (hw : n ≤ w) (lo : (w:ℤ)-1 ≤ p) (hi : p ≤ (w:ℤ)+n-2)
    (empty : Empty B p) :
    ∃ x y, Inside w n x y ∧ (x:ℤ)+y=p+2 ∧ B.arr x y = single := by
  have h : 0 < (lone B (p+1)).card := by change 0 < mono B (p+1); rw [(late_counts B hw lo hi empty).1]; omega
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp h
  obtain ⟨cell,hs,a⟩ := (mem_lone B).mp h
  exact ⟨x,y,cell,by omega,a⟩

theorem late_full (hw : n ≤ w) (lo : (w:ℤ)-1 ≤ p) (hi : p ≤ (w:ℤ)+n-2)
    (empty : Empty B p) {x y : ℕ} (cell : Inside w n x y) (hs : (x:ℤ)+y=p+3) :
    B.arr x y = west ∨ B.arr x y = south := by
  have eq := (late_counts B hw lo hi empty).2
  have full : incoming B (p+2) = layer w n (p+2) := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change _ ≤ (incoming B (p+2)).card
    rw [card_incoming,show p+2-1=p+1 by omega,eq]
  exact ((mem_incoming B).mp (by rw [full]; exact mem_layer.mpr ⟨cell,by omega⟩ :
     (x,y) ∈ incoming B (p+2))).2.2

end Tatami.Layers

