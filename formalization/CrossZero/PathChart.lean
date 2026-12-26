module

public import CrossZero.PathAction

@[expose] public section

/-! One common chart for both flights and the drift. The variables
are ((r,t),g) with h=c*r, and then the original constant drift. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

abbrev Arg := (ℝ × ℝ) × ℝ
abbrev Full := Arg × ℝ
def atPath (r t g δ : ℝ) : Full := (((r,t),g),δ)
def source (x : Full) := data x.1.2 x.2
def coord (x : Full) : Family := ((source x).stretch x.1.1.1,x.1.1.2)

@[simp] lemma source_m (x : Full) : (source x).m = 1 := rfl
@[simp] lemma coord_m (x : Full) : (coord x).1.m = x.1.1.1 := by simp [coord]
@[simp] lemma coord_δ (x : Full) : (coord x).1.δ = x.2 := rfl
@[simp] lemma coord_t (x : Full) : (coord x).2 = x.1.1.2 := rfl
@[simp] lemma coord_face (t g : ℝ) : coord (atPath 0 t g 0) = (Peak.ref 1,t) :=
  Prod.ext (Settings.stretch_zero (p := data g 0) rfl) rfl
@[simp] lemma coord_zero : coord 0 = (Peak.ref 1,0) := coord_face 0 0
@[simp] lemma swap_zero : swap (coord 0) = (Peak.ref (-1),0) := by
  rw [coord_zero];exact swap_limit _ _ _

@[fun_prop] lemma source_c {s : ℕ∞ω} : ContDiff ℝ s source := by
  unfold source data;fun_prop
@[fun_prop] lemma coord_c {s : ℕ∞ω} : ContDiff ℝ s coord := by
  change ContDiff ℝ s (fun x : Full => zoom (x.1.1.1,source x,x.1.1.2))
  fun_prop

lemma actual_eq (c : ℝ) (x : Full) :
    ((coord x).1.actual c) = params (c*x.1.1.1) x.1.2 x.2 := by
  unfold coord
  rw [Settings.stretch_real]
  simp [Settings.actual,params,source,data,Settings.m,Settings.g,Settings.k,
    Settings.b,Settings.a,Settings.δ,mul_comm μ]

structure Setup where
  M : ℝ
  fits : Fits M 1 (-1)
  b : Chart (outer M) (8+1)
  w : Weight b (3+1)
  c : ℝ
  J : ℕ
  v : ℝ
  l : Peak.Shot w c v 1 J
  j : Peak.Shot w c v (-1) J

lemma setup : Nonempty Setup := by
  obtain ⟨M,hM,b,w,he⟩ := Peak.pair 1 3
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,l,j,_⟩ := hJ.exists
  exact ⟨⟨M,hM,b,w,c,J,v,l,j⟩⟩

namespace Setup
variable (P : Setup)

lemma pos : 0 < P.c := P.l.exit.scale
lemma power : 0 < P.J := P.l.power

def phys (x : Full) := params (P.c*x.1.1.1) x.1.2 x.2
def top (x : Full) := P.l.top (coord x)
def Δ (x : Full) := Peak.difference P.l P.j (coord x)
def F (x : Full) := x.2 * Center.shift P.b P.c (coord x) + P.Δ x
def TL (z : Arg) := P.l.tail (coord (z,0))
def TR (z : Arg) := P.j.tail (swap (coord (z,0)))

lemma F_zero (z : Arg) : P.F (z,0) = P.TL z-P.TR z := by
  simp only [F,zero_mul,zero_add,Δ,Peak.difference,TL,TR]

lemma top_eq (x : Full) : P.top x =
    (P.l.e.E (coord x).1-x.1.1.2^P.J)/(P.c*x.1.1.1)^2 := by
  simp only [top,Peak.Shot.top,Peak.Shot.physical,Peak.Cap.height,Peak.turnY,Q,coord_m,coord_t]

end Setup
end CrossZero.Transition
