module

public import CrossZero.CuspCost

@[expose] public section

/-! Bounded logarithmic correction to the speed and its radial derivative.
The derivative of the resolved ray uses u times the derivative of χ. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

def radial (b : Chart K (n+1)) (c : ℝ) (x : BasePoint) :=
  x.1.δ*fderiv ℝ (b.pureCorrection c) x (Z x)

lemma radial_cont (b : Chart K (n+1)) (c : ℝ) : Continuous (radial b c) := by
  have h : Continuous Z := by unfold Z BasePoint.u BasePoint.χ;fun_prop
  exact continuous_fst.snd.snd.snd.mul
    (((pure_c b c).continuous_fderiv one_ne_zero).clm_apply h)

def Mild (b : Chart K (n+1)) (c : ℝ) (p : Settings) :=
  ∀ u ∈ Ioc (0:ℝ) 1, |p.δ*b.pureCorrection c (ray p u)| < 1/4 ∧
    |radial b c (ray p u)| < 1/4

lemma mild_near (b : Chart K (n+1)) (c : ℝ) (hd : p.δ = 0) :
    ∀ᶠ q in 𝓝 p, 0 < q.m → Mild b c q := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      |q.δ*b.pureCorrection c (q,v)| < 1/4 ∧ |radial b c (q,v)| < 1/4 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro v _
    have hv : Continuous (fun x : BasePoint => x.1.δ*b.pureCorrection c x) :=
      continuous_fst.snd.snd.snd.mul (pure_c b c).continuous
    exact ((hv.abs.tendsto (p,v)).eventually (gt_mem_nhds (by simp [hd]))).and
      (((radial_cont b c).abs.tendsto (p,v)).eventually (gt_mem_nhds (by simp [radial,hd])))
  filter_upwards [hh] with q hq hm u hu
  exact hq _ ⟨Ioc_subset_Icc_self hu,ray_bounds hm hu.1.le⟩

def slopeError (b : Chart K (n+1)) (c : ℝ) (p : Settings) (u : ℝ) :=
  2*(p.δ*b.pureCorrection c (ray p u))+radial b c (ray p u)

lemma full_slope (b : Chart K (n+1)) (c : ℝ) (hm : 0 < p.m) (hu : 0 < u) :
    HasDerivAt (b.full c p) (u*(2+slopeError b c p u)-p.b) u := by
  have hd := ((pure_c b c).differentiable one_ne_zero (ray p u)).hasFDerivAt.comp_hasDerivAt u
    (ray_jet hm.le hu)
  have hq := (((hasDerivAt_id' u).pow 2).sub ((hasDerivAt_id' u).const_mul p.b)).add_const p.g
  have hx := (((hasDerivAt_id' u).pow 2).const_mul p.δ).mul hd
  refine (hq.add hx).congr_deriv ?_
  simp only [slopeError,radial,Function.comp_apply,map_smul,smul_eq_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,Pi.pow_apply]
  rw [show (ray p u).1 = p by rfl]
  field_simp
  ring

lemma Mild.slope (h : Mild b c p) (hu : u ∈ Ioc (0:ℝ) 1) : slopeError b c p u ≤ 1 := by
  obtain ⟨ha,hb⟩ := h u hu
  rw [slopeError]
  linarith [(abs_lt.mp ha).2,(abs_lt.mp hb).2]

lemma Mild.upper (h : Mild b c p) (hm : 0 < p.m) (hl : 0 < l)
    (hlu : l ≤ u) (hu : u ≤ 1) :
    b.full c p u ≤ b.full c p l + (3*u-p.b)*(u-l) := by
  have hf (x : ℝ) (hx : x ∈ Icc l u) := full_slope b c hm (hl.trans_le hx.1)
  rcases hlu.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (b.full c p)
    (fun t => t*(2+slopeError b c p t)-p.b) hlt
    (fun x hx => (hf _ hx).continuousAt.continuousWithinAt)
    (fun x hx => hf _ (Ioo_subset_Icc_self hx))
  have hx' := hl.trans hx.1
  have hs := h.slope ⟨hx',hx.2.le.trans hu⟩
  have hle : (b.full c p u-b.full c p l)/(u-l) ≤ 3*u-p.b := by
    rw [← he]
    nlinarith [hx.2]
  linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hle]

end CrossZero.Cusp
