module

public import CrossZero.CornerLanding

@[expose] public section

/-! Left flight in momentum. The first component is the reciprocal
height divided by the incoming label. The whole limiting arc is affine. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ h v₀ : ℝ} {y₀ : Trial}

abbrev Local := Trial × Plane
def D (v : ℝ) := v*(v-1)
def scale (x : Family) (z : Plane) : Plane := (x.2*z.1,z.2)
def flow (c : ℝ) (y : Local) : Plane :=
  let z := y.2
  let x := y.1.1
  let v := z.2
  (-y.1.2/D v) • (z.1*v,G c (x.1,x.2*z.1) v)
def domain (c : ℝ) := {y : Local | 0 < y.2.1 ∧ y.2.2 < 0 ∧
    (c*y.1.1.1.m)^2*(y.1.1.2*y.2.1) < 1}
def path (z : Plane) (a t : ℝ) : Plane :=
  (z.1*(1-z.2+a*t)/(1-z.2),z.2-a*t)

lemma D_pos (h : v < 0) : 0 < D v := mul_pos_of_neg_of_neg h (by linarith)
lemma domain_open (c : ℝ) : IsOpen (domain c) := by
  have hh : Continuous (fun y : Local => (c*y.1.1.1.m)^2*(y.1.1.2*y.2.1)) := by
    unfold Settings.m;fun_prop
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.snd (continuous_const (y := (0:ℝ)))).inter
      (isOpen_lt hh (continuous_const (y := (1:ℝ)))))

lemma flow_c {j : ℕ∞ω} (c : ℝ) (y : Local) (hy : y ∈ domain c) :
    ContDiffAt ℝ j (flow c) y := by
  have hn := (D_pos hy.2.1).ne'
  have hh := H_c (r := j) c
  have ha := A_c (r := j) c
  have hc := C_c (r := j) c
  have hd : ContDiff ℝ j D := by unfold D;fun_prop
  unfold flow G
  fun_prop (disch := exact hn)

lemma reference (c : ℝ) (hz : 0 < z.1) (hv : z.2 < 0) (ha : 0 < a) :
    Arc (flow c) (domain c) (tip,a) z (path z a) := by
  have hs : 0 < 1-z.2 := by linarith
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < (path z a t).1 ∧ (path z a t).2 < 0 :=
    ⟨div_pos (mul_pos hz (add_pos_of_pos_of_nonneg hs (mul_nonneg ha.le ht.1))) hs,
      sub_neg_of_lt (hv.trans_le (mul_nonneg ha.le ht.1))⟩
  refine ⟨by simp only [path,mul_zero,add_zero,_root_.sub_zero,mul_div_cancel_right₀ _ hs.ne'],
    fun t ht => ⟨(hp _ ht).1,(hp _ ht).2,by simp [origin]⟩,fun t ht => ?_⟩
  have ht' := (hasDerivAt_id' t).const_mul a
  refine ((((ht'.const_add (1-z.2)).const_mul z.1).div_const (1-z.2)).prodMk
    (ht'.const_sub z.2)).congr_deriv ?_
  have hn : z.2-a*t < 0 := (hp _ ht).2
  have hu : z.2-a*t-1 < 0 := by linarith
  simp only [flow,G,C_base,A_base,H_base,zero_mul,one_mul,add_zero,Prod.smul_mk,
    smul_eq_mul,path,D,Prod.mk.injEq]
  constructor <;> field_simp [hn.ne,hu.ne]
  ring

lemma scale_jet (c : ℝ) (x : Family) (s : ℝ) (z : Plane) :
    Jet (scale x) z (flow c ((x,s),z)) ((-s/D z.2) • (field c (x.1,scale x z)).2) := by
  have hi := Jet.identity z (flow c ((x,s),z))
  refine ((hi.fst.scalar x.2).prod hi.snd).change ?_
  simp only [scale,flow,field,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,and_true]
  ring

end Left
end CrossZero.UpperArc.Corner
