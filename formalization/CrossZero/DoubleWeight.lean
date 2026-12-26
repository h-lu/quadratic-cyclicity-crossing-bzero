module

public import CrossZero.DoubleNormalize
public import CrossZero.Attenuation

@[expose] public section

/-! A scalar integrating factor obtained by the graph transform.
The transport law stays smooth at a first or a double zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

abbrev Line := Par × ℝ
def zone := Icc (-3:ℝ) 2
def source (y : ℝ) := Real.smoothTransition (-y-2)
def stem (c : ℝ) (x : Family × ℝ) :=
  D c (baseP + x.2 • x.1.1) (1+x.2*x.1.2)
def speed (c : ℝ) (x : Line) := divide (stem c) ((x.1.2,x.2),x.1.1)

lemma stem_zero (c : ℝ) (x : Family) : stem c (x,0) = 0 := by
  simp [stem,D_ref c one_pos,f]

lemma speed_c (c y : ℝ) : ContDiffAt ℝ 16 (speed c) (0,y) := by
  have hh : ContDiffAt ℝ (15+2:ℕ) (stem c) (((0:Settings),y),0) := by
    refine ContDiffAt.comp (g := fun x : Family => D c x.1 x.2)
      (f := fun x : Family × ℝ => (baseP + x.2 • x.1.1,1+x.2*x.1.2))
      _ ?_ (by fun_prop)
    simpa using D_c c one_pos 17
  exact (divide_smooth_zero (n := 15) hh).comp (0,y)
    (f := fun x : Line => ((x.1.2,x.2),x.1.1)) (by fun_prop)

lemma speed0 (c y : ℝ) : speed c (0,y) = 0 := by
  change divide (stem c) (((0:Settings),y),0) = 0
  rw [divide,ite_eq_left rfl,lastD]
  have h : HasDerivAt (fun t : ℝ => stem c ((0,y),t)) 0 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add 1
    have hh := ((hd.sub_const 1).pow 2).div hd (by norm_num)
    refine (hh.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (a := (0:ℝ))
      (by norm_num))] with r hr
    simp only [stem,smul_zero,add_zero,D_ref c hr,f]
    rfl
  exact h.deriv

lemma speed_eq (c : ℝ) (hκ : 0 < κ) (p : Settings) (y : ℝ) :
    κ * speed c (par κ p,y) = D c p (1+κ*y) := by
  rw [show κ * speed c (par κ p,y) = _ from divide_mul (stem c) (((par κ p).2,y),κ),
    stem_zero,_root_.sub_zero]
  simp only [stem,par,smul_inv_smul₀ hκ.ne',add_sub_cancel]

lemma source_c (n : ℕ) : ContDiff ℝ n source :=
  ((Real.smoothTransition.contDiff (n := (⊤:ℕ∞))).of_le (by simp)).comp
    (f := fun y : ℝ => -y-2) (by fun_prop)

def forcing (c : ℝ) (z : Lift) : Plane :=
  let v := speed c (z.1,z.2.1)
  (-v,z.2.2 + v * deriv source z.2.1)

lemma forcing_c (c y v : ℝ) : ContDiffAt ℝ 16 (forcing c) (0,y,v) := by
  have hh := (speed_c c y).comp ((0:Par),y,v) (f := fun z : Lift => (z.1,z.2.1)) (by fun_prop)
  have hd : ContDiff ℝ 16 (deriv source) := ContDiff.deriv' ((source_c 17).of_le (by norm_num))
  exact hh.neg.prodMk (contDiffAt_snd.snd.add (hh.mul
    (hd.contDiffAt.comp _ (f := fun z : Lift => z.2.1) contDiffAt_snd.fst)))

structure Kernel (c : ℝ) where
  B : Line → ℝ
  smooth : ContDiff ℝ 16 B
  close : ∀ p y, |B (p,y)-source y| ≤ 1/2
  law : ∀ᶠ p in 𝓝 (0:Par), ∀ y ∈ zone, ∃ d,
    HasDerivAt (fun t => B (p,t)) d y ∧ speed c (p,y)*d = source y-B (p,y)

theorem kernel (c : ℝ) : Nonempty (Kernel c) := by
  obtain ⟨g,hg⟩ := param_graph (W := forcing c) (n := 15) (ε := 1/2) (still ℝ)
    (show IsCompact zone from isCompact_Icc) (by norm_num)
    (fun y _ v _ => forcing_c c y v) (fun y _ v _ => by simp [forcing,speed0,still])
  let B (x : Line) := g x + source x.2
  refine ⟨⟨B,hg.smooth.add ((source_c 16).comp contDiff_snd),fun q y => ?_,?_⟩⟩
  · simpa [B] using hg.bound q y
  filter_upwards [hg.law] with q hq y hy
  have he := (hq _ hy).1
  let d := fderiv ℝ g (q,y) (0,1)
  have hh : -speed c (q,y) * d = g (q,y)+speed c (q,y)*deriv source y := by
    change ( -speed c (q,y)) • (fderiv ℝ g (q,y) (0,1)) = _
    rw [← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
    exact he
  have hd : HasDerivAt (fun t => g (q,t)) d y :=
    (Jet.of_has ((hg.smooth.differentiable (by norm_num)) _).hasFDerivAt _).along
      ((hasDerivAt_const y q).prodMk (hasDerivAt_id' y))
  exact ⟨_,hd.add (((source_c 1).differentiable (by norm_num)) y).hasDerivAt,by
    dsimp [B];linarith⟩

end CrossZero.UpperArc.Double
