module

public import CrossZero.CuspFixedFoot

@[expose] public section

/-! Joint motion of the free coefficients and the entrance foot.
All boundary terms left after weighting by the speed are continuous. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}

variable {d s κ : ℝ} {Y : ℝ → ℝ}

def residue (W : Weight b (N+1)) (c v θ κ : ℝ) (z : Zoom) :=
  -(scaleD c z*z.1*b.scaled c z)*paramD (logUnit W c v) θ (zoom z) +
    z.1*paramD (b.speedIn c) θ (zoom z) - κ*W.denominator c (fixedV v) (zoom z)

lemma partial_comp {F : Foot → ℝ} (hf : DifferentiableAt ℝ F (p,y))
    (hY : Y 0 = y) (hy : HasDerivAt Y s 0) :
    HasDerivAt (fun t => F (shift p θ t,Y t))
      (paramD F θ (p,y)+s*Saddle.lastD F (p,y)) 0 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const _ p).prodMk (hasDerivAt_id' _))
  have he : (p,y) = (shift p θ 0,Y 0) := by simp [hY]
  have hu := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((shift_deriv p θ 0).prodMk hy) he
  have hh : Saddle.lastD F (p,y) = fderiv ℝ F (p,y) (0,1) := hd.deriv
  apply hu.congr_deriv
  rw [hh,show (direction θ,s) = ((direction θ,0) : Foot)+s • ((0,1) : Foot) by simp,
    map_add,map_smul,smul_eq_mul]
  rfl

lemma partial_value (h : ClearInlet W c v (zoom z)) (hc : 0 < c) (hr : 0 < z.1)
    (θ s : ℝ) :
    let d := scaleD c z
    let F := W.J c d (fixedV v)
    z.1*b.scaled c z*(paramD F θ (zoom z)+s*Saddle.lastD F (zoom z)) =
      d*z.1*b.scaled c z*costJet b c θ z +
        residue W c v θ (z.1*s/z.2.2) z := by
  dsimp only
  have hi := h.inlet.self_of_nhds
  have hy : 0 < z.2.2 := hi.pos
  have hl : 0 < scaleD c z := pow_pos (mul_pos hc hr) _
  have he : b.speedIn c (zoom z) = scaleD c z*b.scaled c z := b.speed_scale _ _ _ hy.le
  have hp : 0 < b.scaled c z := pos_of_mul_pos_right (he.symm.trans_gt h.speed_pos) hl.le
  have hh := hi.valid.choose_spec.1.J_law (scaleD c z) hi.range hi.reg h.path
  change z.2.2*Saddle.lastD (W.J c (scaleD c z) (fixedV v)) (zoom z) =
    -(scaleD c z)*W.denominator c (fixedV v) (zoom z)/b.speedIn c (zoom z) at hh
  rw [he] at hh
  have he' := (eq_div_iff (mul_pos hl hp).ne').mp hh
  have hD : Saddle.lastD (W.J c (scaleD c z) (fixedV v)) (zoom z) =
      -W.denominator c (fixedV v) (zoom z)/(z.2.2*b.scaled c z) := by
    rw [eq_div_iff (mul_pos hy hp).ne']
    apply mul_left_cancel₀ hl.ne'
    linear_combination he'
  rw [hD,h.partial_eq θ _ hc,he,costJet,largeEntry_eq,residue]
  change _ = scaleD c z*z.1*b.scaled c z*
    deriv (fun t => b.cost c (shift (zoom z).1 θ t) ((zoom z).1.m*(zoom z).2) 1) 0 + _
  field_simp
  ring

lemma residue_c (h : Station W c v p.a p.k) (hd : p.δ = 0) (hy : 0 ≤ y) :
    ContinuousAt (fun x : ℝ × ℝ × Zoom => residue W c v x.1 x.2.1 x.2.2) (0,0,0,p,y) := by
  let u : ℝ × ℝ × Zoom := (0,0,0,p,y)
  have h₁ := logUnit_c h hy
  have h₂ : ContDiffAt ℝ 1 (b.speedIn c) (atLimit p.a p.k,y) :=
    (b.speedIn_c c hy).of_le (by norm_cast;omega)
  have h₃ := (W.denominator_near (Nat.succ_pos _) h.exit h.norm hy (V := fixedV v)
    h.level contDiffAt_const).self_of_nhds.2.2.continuousAt
  rw [← zoom_zero hd] at h₁ h₂ h₃
  have hz : ContinuousAt (fun x : ℝ × ℝ × Zoom => zoom x.2.2) u :=
    (zoom_c (s := 1)).continuous.continuousAt.comp continuousAt_snd.snd
  have ht : ContinuousAt (fun x : ℝ × ℝ × Zoom => (x.1,zoom x.2.2)) u :=
    continuousAt_fst.prodMk hz
  have hs := (b.scaled_c c hy 0 p).continuousAt.comp (x := u) continuousAt_snd.snd
  have hr := ((scaleD_c (s := 1) c).continuous.continuousAt.comp (x := u) continuousAt_snd.snd)
  exact ((((hr.mul continuousAt_snd.snd.fst).mul hs).neg.mul ((partial_c h₁).comp (f := fun x : ℝ × ℝ × Zoom => (x.1,zoom x.2.2)) (x := u) ht)).add
    (continuousAt_snd.snd.fst.mul ((partial_c h₂).comp (f := fun x : ℝ × ℝ × Zoom => (x.1,zoom x.2.2)) (x := u) ht))).sub
    (continuousAt_snd.fst.mul (h₃.comp (f := fun x : ℝ × ℝ × Zoom => zoom x.2.2) (x := u) hz))

end CrossZero.Cusp
