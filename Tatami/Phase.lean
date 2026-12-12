module
public import Tatami.Bridge

/-! From an alternating direction schedule to a single actual turn. -/
@[expose] public section

namespace Tatami.Phase
open Diagonal Diagonal.Arrow Separation Bridge

variable {w n : ℕ} {B : Board w n} {u v : ℤ} {f : ℤ → ℤ}

structure Schedule (B : Board w n) (f : ℤ → ℤ) : Prop where
  binary : ∀ p, f p = 0 ∨ f p = 1
  active : ∀ p, Active B p (f p)
  change : ∀ p, f (p-1) ≠ f p →
    ¬ (Horizontal B (p-1) ∧ Vertical B (p-1))
  occupied : ∀ p, f (p-1) ≠ f p → ¬ (Horizontal B p ∧ Vertical B p)

theorem mixed_turn (left : ¬ (Horizontal B (u-1) ∧ Vertical B (u-1)))
    (right : ¬ (Horizontal B u ∧ Vertical B u))
    (pair : (Horizontal B (u-1) ∧ Horizontal B u) ∨
            (Vertical B (u-1) ∧ Vertical B u)) :
    ∃ v, Turn B u v ∧ Interior n w u v := by
  classical
  have toEast (p : ℤ) (h : ¬ Vertical B p) :
      ∃ x y, Inside w n x y ∧ (x:ℤ)+y=p+1 ∧ B.arr x y = east := by
    by_contra a
    exact h fun x y hxy eq e => a ⟨x,y,hxy,eq,e⟩
  have toNorth (p : ℤ) (h : ¬ Horizontal B p) :
      ∃ x y, Inside w n x y ∧ (x:ℤ)+y=p+1 ∧ B.arr x y = north := by
    by_contra a
    exact h fun x y hxy eq e => a ⟨x,y,hxy,eq,e⟩
  rcases pair with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨x,y,xy,s,e⟩ := toEast u (fun h => right ⟨r,h⟩)
    obtain ⟨i,j,ij,t,e'⟩ := toEast (u-1) (fun h => left ⟨l,h⟩)
    obtain ⟨hi,back⟩ := B.right i j ij e'
    have inside : Inside w n (i+1) j := by unfold Inside at *; omega
    have a := turn_exists B xy inside (by omega) (.inl e) (.inl back)
    rw [show (x:ℤ)+y-1 = u by omega] at a
    exact a
  · obtain ⟨x,y,xy,s,e⟩ := toNorth (u-1) (fun h => left ⟨h,l⟩)
    obtain ⟨i,j,ij,t,e'⟩ := toNorth u (fun h => right ⟨h,r⟩)
    obtain ⟨hy,back⟩ := B.up x y xy e
    have inside : Inside w n x (y+1) := by unfold Inside at *; omega
    have a := turn_exists B inside ij (by omega) (.inr back) (.inr e')
    rw [show (x:ℤ)+(↑(y+1:ℕ))-1 = u by omega] at a
    exact a

theorem Schedule.turn (s : Schedule B f) (jump : f (u-1) ≠ f u) :
    ∃ v, Turn B u v ∧ Interior n w u v := by
  apply mixed_turn (s.change u jump) (s.occupied u jump)
  have l := s.active (u-1)
  have r := s.active u
  have a := s.binary (u-1)
  have b := s.binary u
  unfold Active at l r
  split at l <;> split at r
  · exact .inl ⟨l,r⟩
  · omega
  · omega
  · exact .inr ⟨l,r⟩

theorem interval {x y : ℤ} (le : x ≤ y)
    (same : ∀ u, x < u → u ≤ y → f (u-1) = f u) : f x = f y := by
  by_cases he : x = y
  · rw [he]
  exact (interval (y := y-1) (by omega) (fun i a b => same i a (by omega))).trans
    (same y (by omega) le_rfl)
termination_by (y-x).toNat
decreasing_by omega

theorem firstJump (s : Schedule B f) (P : ℤ → Prop)
    (ex : ∃ u, P u ∧ f (u-1) ≠ f u) :
    ∃ u, P u ∧ f (u-1) ≠ f u ∧ ∀ i, P i → i < u → f (i-1) = f i := by
  classical
  let Q := fun k : ℕ => P k ∧ f ((k:ℤ)-1) ≠ f k
  have E : ∃ k, Q k := by
    obtain ⟨u,pu,j⟩ := ex
    obtain ⟨v,_,int⟩ := s.turn j
    unfold Interior at int
    refine ⟨u.toNat, ?_⟩
    unfold Q
    rw [show (u.toNat:ℤ) = u by omega]
    exact ⟨pu,j⟩
  obtain ⟨a,b⟩ := Nat.find_spec E
  refine ⟨Nat.find E, a, b, ?_⟩
  intro i hi lt
  by_contra j
  obtain ⟨v,_,int⟩ := s.turn j
  unfold Interior at int
  apply Nat.find_min E (m := i.toNat) (by omega)
  unfold Q
  rw [show (i.toNat:ℤ) = i by omega]
  exact ⟨hi,j⟩

lemma match_phase (s : Schedule B f) {i j : ℤ} (eq : f i = f j) :
    Active B i (f j) := eq ▸ s.active i

theorem Schedule.together (s : Schedule B f) {a b c d : ℤ}
    (ja : f (a-1) ≠ f a) (jb : f (b-1) ≠ f b)
    (ta : Turn B a c) (tb : Turn B b d)
    (lt : a < b) (flat : ∀ i, a < i → i < b → f (i-1) = f i) :
    Conserves n w a c b d (f a) := by
  intro t eq lo hi
  have ff (i : ℤ) (h : a ≤ i) (k : i < b) : f i = f a :=
    (interval h (fun u x y => flat u x (by omega))).symm
  have e := ff (b-1) (by omega) (by omega)
  refine overlap B ta tb lt (fun i x y => switch_parity B eq (match_phase s (ff i x y))) ?_ ?_ lo hi
  · exact switch_parity B (by have := s.binary a; have := s.binary (a-1); omega) (s.active (a-1))
  · exact switch_parity B (by have := s.binary a; have := s.binary b; omega) (s.active b)

/-- Three switches would require twice the height in width. Zero or two
would exhaust the monomer budget. -/
theorem single_phase (s : Schedule B f) (hw : n ≤ w)
    (large : ((singles B).card:ℤ) + ((w:ℤ)-n) + 4 ≤ n) :
    ∃ u v r, (r=0 ∨ r=1) ∧ Interior n w u v ∧ Turn B u v ∧
      (∀ p, p < u → f p = r) ∧ (∀ p, u ≤ p → f p = 1-r) := by
  have ex : ∃ u, True ∧ f (u-1) ≠ f u := by
    by_contra bad
    have flat : ∀ i, f (i-1) = f i := fun i => by
      by_contra j
      exact bad ⟨i,trivial,j⟩
    have all (i : ℤ) : f i = f 0 := by
      rcases le_total i 0 with h|h
      · exact interval h fun a _ _ => flat a
      · exact (interval h fun a _ _ => flat a).symm
    have := no_turn B hw (by omega) (fun i => match_phase s (all i))
    omega
  obtain ⟨a,_,ja,first⟩ := firstJump s _ ex
  obtain ⟨c,ta,ia⟩ := s.turn ja
  have pre (i : ℤ) (h : i < a) : f i = f (a-1) :=
    interval (by omega) fun j _ y => first j trivial (by omega)
  have nj : ¬ ∃ b, a < b ∧ f (b-1) ≠ f b := by
    intro ex2
    obtain ⟨b,ab,jb,second⟩ := firstJump s _ ex2
    obtain ⟨d,tb,ib⟩ := s.turn jb
    have ab' := s.together ja jb ta tb ab second
    have stop (i : ℤ) (h : b < i) : f (i-1) = f i := by
      by_contra j
      obtain ⟨k,bk,jk,third⟩ := firstJump s (fun i => b < i) ⟨i,h,j⟩
      obtain ⟨e,tk,ik⟩ := s.turn jk
      have bk' := s.together jb jk tb tk bk third
      have := three_require_double_width (by omega) ia ib ik ab' bk'
      omega
    have mid (i : ℤ) (h : a ≤ i) (k : i < b) : f i = f a :=
      (interval h (fun j x y => second j x (by omega))).symm
    have back := mid (b-1) (by omega) (by omega)
    have bin := s.binary a
    have bin' := s.binary (a-1)
    have bin'' := s.binary b
    have := two_turns B (r := f a) hw (by omega) ab ia ib ta tb
      (fun i h => by rw [show 1-f a = f (a-1) by omega]; exact match_phase s (pre i h))
      (fun i h k => match_phase s (mid i h k))
      (fun i h => by
        rw [show 1-f a = f b by omega]
        exact match_phase s (interval h (fun j x _ => stop j x)).symm)
    omega
  refine ⟨a,c,f (a-1),s.binary _,ia,ta,pre,?_⟩
  intro i h
  have eq : f a = f i := interval h fun j x _ => by
    by_contra k
    exact nj ⟨j,x,k⟩
  have := s.binary a
  have := s.binary (a-1)
  omega

end Tatami.Phase
