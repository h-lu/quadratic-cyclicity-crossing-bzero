module

public import CrossZero.PoleEntry
public import CrossZero.StrongProjection

@[expose] public section

/-! Angular motion in log radial time at the limiting double point.
A blow-up in parameters and angle supplies the small vector field
needed for the strong projection. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

abbrev baseP := ref (-2)
abbrev Bundle := Settings × Plane
abbrev zeroX : Bundle := (baseP,0,1)
def F (c : ℝ) (x : Bundle) :=
  Pole.move c x.1 x.2.1 x.2.2 / grow c x.1 x.2.1 x.2.2
def f (u : ℝ) := (u-1)^2/u

lemma F_zero (c t : ℝ) : F c (baseP,t,1) = 0 := by
  norm_num [F,baseP,Pole.move]

lemma F_base (c u : ℝ) (ht : t < 1) : F c (baseP,t,u) = f u := by
  simp only [F,baseP,Pole.move,edge_ref,loss_ref,grow_ref,f]
  have h : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  rw [show 1 + -2*u +u^2-t*(1 + -2*u +u^2) = (u-1)^2*(1-t) by ring,
    mul_div_mul_right _ _ h]

lemma F_c (c : ℝ) (n : ℕ) : ContDiffAt ℝ n (F c) zeroX := by
  have hs : ContDiffAt ℝ n (fun x : Bundle => slope c x.1) zeroX :=
    (slope_c c (-2) n).comp zeroX (f := Prod.fst) contDiffAt_fst
  have hg : grow c zeroX.1 zeroX.2.1 zeroX.2.2 ≠ 0 := by simp [baseP]
  unfold F
  refine ContDiffAt.div (f := fun x : Bundle => Pole.move c x.1 x.2.1 x.2.2)
    (g := fun x : Bundle => grow c x.1 x.2.1 x.2.2) ?_ ?_ hg
  · unfold Pole.move edge Pole.H loss Peak.b Peak.B Peak.d Settings.a Settings.b Settings.m
      Settings.g Settings.δ
    fun_prop
  · unfold grow Peak.d Settings.m Settings.δ
    fun_prop

abbrev Par := ℝ × Settings
abbrev Lift := Par × Plane
abbrev Input := (Settings × Plane) × ℝ

def raw (c : ℝ) (q : Input) :=
  F c (baseP + q.2 • q.1.1,q.1.2.2,1+q.2*q.1.2.1)
def rate (c : ℝ) (x : Lift) :=
  divide (raw c) ((x.1.2,x.2),x.1.1)

lemma rate_c (c y : ℝ) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (rate c) (0,y,0) := by
  have hh : ContDiffAt ℝ (n+2:ℕ) (raw c) (((0:Settings),y,0),0) := by
    unfold raw
    refine ContDiffAt.comp (g := F c)
      (f := fun q : Input => (baseP + q.2 • q.1.1,q.1.2.2,1+q.2*q.1.2.1))
      _ ?_ (by fun_prop)
    simpa [zeroX] using F_c c (n+2)
  exact (divide_smooth_zero hh).comp (0,y,0)
    (f := fun x : Lift => ((x.1.2,x.2),x.1.1)) (by fun_prop)

lemma rate_zero (c y : ℝ) : rate c (0,y,0) = 0 := by
  change divide (raw c) (((0:Settings),y,0),0) = 0
  rw [divide,ite_eq_left rfl,lastD]
  have h : HasDerivAt (fun t : ℝ => raw c ((0,y,0),t)) 0 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add 1
    have hh := ((hd.sub_const 1).pow 2).div hd (by norm_num)
    refine (hh.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards with r
    simp only [raw,smul_zero,add_zero,F_base c _ zero_lt_one,f]
    rfl
  exact h.deriv

def par (κ : ℝ) (p : Settings) : Par := (κ,κ⁻¹ • (p-baseP))
def coord (κ u : ℝ) := (u-1)/κ

lemma rate_eq (c : ℝ) (hκ : 0 < κ) (p : Settings) (t y : ℝ) :
    κ * rate c (par κ p,y,t) = F c (p,t,1+κ*y) := by
  rw [show κ * rate c (par κ p,y,t) = _ from divide_mul (raw c) (((par κ p).2,y,t),κ)]
  simp only [raw,par,smul_inv_smul₀ hκ.ne',add_sub_cancel,zero_smul,add_zero,zero_mul,
    F_zero]
  exact _root_.sub_zero _

lemma coord_eq (hκ : 0 < κ) (u : ℝ) : 1+κ*coord κ u = u := by
  rw [coord,mul_div_cancel₀ _ hκ.ne',add_sub_cancel]

end CrossZero.UpperArc.Double
