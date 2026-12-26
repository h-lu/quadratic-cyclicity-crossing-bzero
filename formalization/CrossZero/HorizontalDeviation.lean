module

public import CrossZero.HorizontalGraph

@[expose] public section

/-! Exact invariant graph and the equation of the deviation from it. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

variable {A : Point → Plane} {c : ℝ} {y : BasePoint} {n : ℕ}

lemma graph_jet (ha : Differentiable ℝ A) (x : Point) :
    Jet (graph A) x (0,Z x.2) ((2-x.2.χ)*graph A x + excess A x) := by
  let v : Point := (0,Z x.2)
  have hi := Jet.identity x v
  have hu := hi.snd.snd.fst
  have hm := hi.snd.fst.fst.fst
  have hd := hi.snd.fst.snd.snd.snd
  have hp := ((hi.fst.pow 3).mul hd).mul (hu.pow 2)
  have hj : Jet A x v (dz A x) := ⟨ha x,rfl⟩
  have h1 := Jet.const x v (1:ℝ)
  have hg := hp.mul ((hm.mul (h1.add hj.fst)).add (hu.mul (h1.add hj.snd)))
  refine hg.change ?_
  simp only [graph,value,pre,excess,correctionPair,v,Z,Settings.m,Settings.δ,
    BasePoint.u,BasePoint.χ,Prod.fst_zero,Prod.snd_zero]
  norm_num
  ring

lemma excess_law (h : sectionTangent reversed A c y) :
    drive A (c,y)*excess A (c,y) = force c y-graph A (c,y) := by
  have hp := section_pair h
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,smul_eq_mul] at h1 h2
  unfold excess graph value
  change drive A (c,y) * (pre (c,y) * (y.1.m*(correctionPair A (c,y)).1+
    y.u*(correctionPair A (c,y)).2)) = pre (c,y)*(y.1.m+y.u) -
      pre (c,y)*(y.1.m*(1+(A (c,y)).1)+y.u*(1+(A (c,y)).2))
  linear_combination pre (c,y)*y.1.m*h1 + pre (c,y)*y.u*h2

lemma graph_tangent (ha : Differentiable ℝ A) (h : sectionTangent reversed A c y) :
    fderiv ℝ (graph A) (c,y) (0,drive A (c,y) • Z y) =
      vertical c y (graph A (c,y)) := by
  rw [show ((0:ℝ),drive A (c,y) • Z y) = drive A (c,y) • ((0:ℝ),Z y) by simp,
    map_smul,smul_eq_mul,(graph_jet ha (c,y)).eq]
  change drive A (c,y)*((2-y.χ)*graph A (c,y)+excess A (c,y)) =
    graph A (c,y)*(-1+(2-y.χ)*drive A (c,y))+force c y
  linear_combination excess_law h

def secant (A : Point → Plane) (x : State) :=
  -tilt x.2.1-x.2.1.1.k*x.2.1.χ^2*(2*graph A (x.1,x.2.1)+x.2.2)

def rates (A : Point → Plane) (x : State) : Plane :=
  let y := x.2.1
  let d := W x.1 y (graph A (x.1,y)+x.2.2)
  (d,1-(2-y.χ)*d+excess A (x.1,y)*secant A x)

lemma secant_eq (A : Point → Plane) (x : State) :
    (rates A x).1 - drive A (x.1,x.2.1) = x.2.2*secant A x := by
  dsimp [rates,drive,W,secant]
  ring

lemma rates_c (ha : ContDiff ℝ (n+1:ℕ) A) : ContDiff ℝ n (rates A) := by
  let j (x : State) := (x.1,x.2.1)
  have hj : ContDiff ℝ n j := contDiff_fst.prodMk contDiff_snd.fst
  have hh := ha.of_le (show (n : ℕ∞ω) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
  have hg := (graph_c hh).comp hj
  have he := (excess_c ha).comp hj
  have hw := cmW_comp contDiff_fst contDiff_snd.fst (hg.add contDiff_snd.snd)
  have hs : ContDiff ℝ n (secant A) := by
    unfold secant tilt BasePoint.χ Settings.k Settings.a
    change ContDiff ℝ n (fun x : State => -(1-x.2.1.2.2+x.2.1.1.1.2*x.2.1.2.2)-
      x.2.1.1.2.1.1*x.2.1.2.2^2*(2*(graph A ∘ j) x+x.2.2))
    fun_prop
  exact hw.prodMk ((contDiff_const.sub ((contDiff_const.sub contDiff_snd.fst.snd.snd).mul hw)).add
    (he.mul hs))

lemma rates_zero (A : Point → Plane) (y : BasePoint) : rates A (0,y,0) = (0,1) := by
  simp [rates,W,graph,value,excess,pre]

lemma has_rates (ha : ContDiff ℝ (n+1:ℕ) A) (K : Set BasePoint) :
    Rates (rates A) Z move K n :=
  ⟨fun _ _ => (rates_c ha).contDiffAt,fun _ _ => cmZ.contDiffAt,fun y _ => move_smooth y,
    fun y _ => move_zero y,fun _ _ => Eventually.of_forall (rates_zero A)⟩

lemma deviation_eq {w : ℝ} (h : sectionTangent reversed A c y) :
    vertical c y (graph A (c,y)+w) -
    (rates A (c,y,w)).1*((2-y.χ)*graph A (c,y)+excess A (c,y)) =
      -(rates A (c,y,w)).2*w := by
  let r := (rates A (c,y,w)).1
  change (graph A (c,y)+w)*(-1+(2-y.χ)*r)+force c y -
      r*((2-y.χ)*graph A (c,y)+excess A (c,y)) =
      -(1-(2-y.χ)*r+excess A (c,y)*secant A (c,y,w))*w
  have hs : r-drive A (c,y) = w*secant A (c,y,w) := secant_eq _ _
  linear_combination -excess A (c,y)*hs - excess_law h

end CrossZero.Horizontal
