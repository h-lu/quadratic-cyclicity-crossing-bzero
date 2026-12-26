module

public import CrossZero.ReflectedLimit

@[expose] public section

/-! The three independent odd parameter variations at a fixed negative
base point. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

def line (d : ℝ) (w : Axis) (t : ℝ) : Params := ref d + t • vel w
@[simp] lemma line_zero (d : ℝ) (w : Axis) : line d w 0 = ref d := by simp [line]

lemma line_der (d : ℝ) (w : Axis) : HasDerivAt (line d w) (vel w) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (vel w)).const_add (ref d)
lemma line_tends (d : ℝ) (w : Axis) : Tendsto (line d w) (𝓝 0) (𝓝 (ref d)) := by
  simpa using (line_der d w).continuousAt.tendsto

variable {d : ℝ} {w : Axis} {F : Params → ℝ}

lemma var_der (w : Axis) (h : DifferentiableAt ℝ F (ref d)) :
    HasDerivAt (fun t => F (line d w t)) (variation F d w) 0 := by
  have hd := h.hasFDerivAt
  rw [← line_zero d w] at hd
  simpa only [line_zero,variation] using! hd.comp_hasDerivAt 0 (line_der d w)

lemma variation_smul (r : ℝ) (w : Axis) : variation F d (r • w) = r * variation F d w := by
  have h : vel (r • w) = r • vel w := by simp [vel]
  rw [variation,variation,h,map_smul,smul_eq_mul]

lemma variation_add (v w : Axis) : variation F d (v+w) = variation F d v + variation F d w := by
  have h : vel (v+w) = vel v + vel w := by simp [vel]
  rw [variation,variation,variation,h,map_add]

namespace Law
variable (l : Law d)

lemma var_B (w : Axis) : variation l.B d w = w.2.2 * deltaD l.B d := by
  have hc := l.Bc.differentiableAt (by norm_num)
  let v : Axis := (w.1,w.2.1,0)
  have hz : (fun t => l.B (line d v t)) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [(line_tends d v).eventually l.zero_line] with t ht
    exact ht (by simp [line,vel,v,Params.δ,ref,base])
  have h1 := (var_der v hc).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz)
  have he : line d (0,0,1) = drift d := by ext t <;> simp [line,ref,base,vel,drift]
  have h2 := (var_der (0,0,1) hc).deriv
  rw [he] at h2
  have hh : w = v + w.2.2 • ((0,0,1):Axis) := by ext <;> simp [v]
  conv_lhs => rw [hh,variation_add,variation_smul,h1,zero_add,← h2]
  rfl

lemma var_floor (w : Axis) : variation₂ l.floor d w = w.2.2 * deltaD l.B d := by
  have hc := l.Bc.differentiableAt (by norm_num)
  have hp := (hc.hasFDerivAt.comp (f := @Prod.fst Params ℝ) (tip d) hasFDerivAt_fst).add l.tail_flat
  rw [variation₂,← l.var_B,variation,show fderiv ℝ l.floor (tip d) = _ from hp.fderiv,add_zero]
  rfl

lemma var_E (h : w.2.1 = 0) (h' : w.2.2 = 0) : variation l.E d w = w.1 * alphaD l.E d := by
  have he : line d (1,0,0) = tilt d := by ext t <;> simp [line,ref,base,vel,tilt]
  have h2 := (var_der (1,0,0) (l.Ec.differentiableAt (by norm_num))).deriv
  rw [he] at h2
  have hh : w = w.1 • ((1,0,0):Axis) := by ext <;> simp [h,h']
  conv_lhs => rw [hh,variation_smul,← h2]
  rfl

lemma var_n (h : w.2.2 = 0) :
    variation l.expM d w = -(w.2.1 * rad d) / (d * rad d)^2 := by
  have hd := l.small_d.1
  have hr := rad_pos l.small_d
  let v := line d w
  have he : (fun t => l.expM (v t)) =ᶠ[𝓝 0]
      (fun t => -l.x (v t) / (t*w.2.1-d*l.x (v t)) - 1) := by
    filter_upwards [(line_tends d w).eventually l.expo_on_line] with t ht
    have ha : (v t).δ = 0 := by simp [v,line,vel,ref,base,Params.δ,h]
    rw [expM,ht ha,show (v t).b = t*w.2.1 by simp [v,line,vel,ref,base,Params.b],
      show (v t).B = -d/2 by simp [v,line,vel,ref,base,Params.B]]
    ring
  have hx : HasDerivAt (fun t => l.x (v t)) (variation l.x d w) 0 :=
    var_der w (l.xc.differentiableAt (by simp))
  have h0 : l.x (v 0) = -rad d := by rw [show v 0 = ref d from line_zero d w,l.x0]
  have hne : 0*w.2.1-d*l.x (v 0) ≠ 0 := by rw [h0]; nlinarith [mul_pos hd hr]
  have hg := (((hx.neg.div (((hasDerivAt_id' (0:ℝ)).mul_const w.2.1).sub
    (hx.const_mul d)) hne).sub_const 1).congr_of_eventuallyEq he)
  rw [(var_der w (l.gC.differentiableAt (by norm_num))).unique hg]
  simp only [Pi.sub_apply,Pi.neg_apply,h0]
  ring

end Law
end CrossZero.Saddle
