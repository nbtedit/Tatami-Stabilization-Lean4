module
public import Tatami.Assembly
public import Tatami.Canonical
public import Tatami.Middle
public import Tatami.TrackCharge

/-! Geometry of the centre and the direction, before adding binary choices. -/
@[expose] public section

namespace Tatami.Encoding
open Diagonal Bridge Tracks Stable Separation Core
variable {n d m : ℕ}

structure Key (n d m : ℕ) where
  a : ℤ
  b : ℤ
  h : ℤ
  hh : 0 ≤ h ∧ h ≤ 1
  pay : cost d a b h (center n d a b) = m

namespace Key

variable (k : Key n d m)
def u := (↑(n+d:ℕ):ℤ) - k.b
def r := (k.u + k.h + 1) % 2
def run := Tracks.phase k.u k.r
abbrev Bits := Fin (flips d k.a k.b k.h (center n d k.a k.b)).toNat → Bool

theorem binary : k.r = 0 ∨ k.r = 1 := by unfold r; omega
theorem axis_eq : (k.u + k.r + 1)%2 = k.h := by
  have := k.hh
  unfold r
  omega
theorem back : (↑(n+d:ℕ):ℤ) - k.u = k.b := by unfold u; omega

variable (large : m+d+4 ≤ n)
include large

theorem interior : Interior n (n+d:ℕ) k.u k.a := by
  have fit' := fit (by omega) (by omega) k.pay
  dsimp [center] at fit'
  unfold u Interior
  omega

theorem middle : (↑(n+d:ℕ):ℤ)-n < k.u ∧ k.u < 2*(n:ℤ) := by
  have fit' := fit (by omega) (by omega) k.pay
  dsimp [center] at fit'
  unfold u
  omega

theorem size {B : Board (n+d) n} (h : Normal B k.u k.a k.r) :
    (singles B).card = m := by
  have c := h.count (k.interior large) (by omega) (k.middle large)
  rw [k.axis_eq,k.back,show (↑(n+d:ℕ):ℤ)-n = d by omega,k.pay] at c
  omega

omit large
def Holds (B : Board (n+d) n) : Prop := Shows B k.u k.a k.r

theorem ext_key {k' : Key n d m}
    (eu : k.u = k'.u) (ev : k.a = k'.a) (er : k.r = k'.r) : k = k' := by
  have eb := k.back.symm.trans ((congrArg (fun u => (↑(n+d:ℕ):ℤ) - u) eu).trans k'.back)
  have eh : k.h = k'.h := by rw [← k.axis_eq, ← k'.axis_eq, eu, er]
  cases k
  cases k'
  simp_all only

include large in
theorem unique {k' : Key n d m} {B : Matching.Boards (n+d) n m}
    (h : k.Holds B.1) (h' : k'.Holds B.1) : k = k' := by
  have := B.2.2
  obtain ⟨eu,ev,er⟩ := shows_unique (by omega) (by omega) k.binary
    (k.interior large) h k'.binary (k'.interior large) h'
  exact k.ext_key eu ev er

end Key

theorem hasKey (large : m+d+4 ≤ n) (B : Matching.Boards (n+d) n m) :
    ∃ k : Key n d m, k.Holds B.1 := by
  have hw : n ≤ n+d := by omega
  have actual := B.2.2
  have hm : (singles B.1).card < n-1 := by omega
  obtain ⟨u,v,r,br,hi,h⟩ := exists_shows (B:=B.1) hw (by omega)
  let C := Normalize.reorient B.1 (Tracks.phase u r)
  have normal : Normal C u v r := h
  have size : (singles C).card = m := (Normalize.card_eq _ _ hw hm).trans actual
  have mid := normal.middle hw (by omega)
  have c := normal.count hi hw mid
  rw [size,show (↑(n+d:ℕ):ℤ)-n = d by omega] at c
  let k : Key n d m := ⟨v,(↑(n+d:ℕ):ℤ)-u,(u+r+1)%2,by omega,c.symm⟩
  have eu : k.u = u := by simp [k, Key.u]
  have er : k.r = r := by unfold Key.r; rw [eu]; dsimp [k]; omega
  refine ⟨k,?_⟩
  unfold Key.Holds
  rw [eu,er]
  exact h

def grouped (n d m : ℕ) : Assembly.Code n d m ≃ Σ k : Key n d m, k.Bits where
  toFun c := ⟨⟨c.a,c.b,c.h,c.hh,c.pay⟩,c.bits⟩
  invFun z := ⟨z.1.a,z.1.b,z.1.h,z.1.hh,z.1.pay,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Tatami.Encoding
