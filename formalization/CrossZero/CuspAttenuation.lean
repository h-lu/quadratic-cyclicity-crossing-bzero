module

public import CrossZero.CuspPole

@[expose] public section

/-! Uniform logarithmic variation of the attenuated right branch,
including positive and negative moving saddle labels. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

lemma control_strip (h : Pair W c v) :
    ∃ D > (0:ℝ), ∃ y > (0:ℝ), 0 < h.d.E (origin,y) ∧
      ∀ᶠ u in 𝓝 ((0:ℝ),origin), ∀ t ∈ Icc (0:ℝ) y, h.e.edge u.2 < t →
        ∃ d, |d| ≤ D ∧ HasDerivAt (fun s => paramD (attenuation h) u.1 (u.2,s))
          (d/(t-h.e.τ u.2)^2) t := by
  obtain ⟨D,hD,hd⟩ := bounded_near (errorRate_c h)
  have ht : Tendsto (fun z : (ℝ × Settings) × ℝ => (z.1.1,z.1.2,z.2))
      (𝓝 ((0:ℝ),origin) ×ˢ 𝓝 (0:ℝ)) (𝓝 (0,tip)) :=
    tendsto_fst.fst_nhds.prodMk_nhds (tendsto_fst.snd_nhds.prodMk_nhds tendsto_snd)
  obtain ⟨_,h₁,_,h₂,he⟩ := eventually_prod_iff.mp ((ht.eventually hd).and
    (ht.snd_nhds.eventually ((pole_law h).and h.d.positive)))
  obtain ⟨y,hy,hh⟩ := (nhds_basis_Icc_pos (0:ℝ)).eventually_iff.mp h₂
  have hi (t : ℝ) (hp : t ∈ Icc 0 y) : t ∈ Icc (0-y) (0+y) :=
    ⟨by linarith [hp.1],by simpa using hp.2⟩
  have hj := he h₁.self_of_nhds (hh (hi y (right_mem_Icc.mpr hy.le)))
  refine ⟨D,hD,y,hy,hj.2.2 (by simpa using hy),?_⟩
  filter_upwards [h₁] with u hu t ht hw
  have hk := he hu (hh (hi t ht))
  exact ⟨_,hk.1,hk.2.1 hw u.1⟩

def distanceTo (h : Pair W c v) (x : Foot) := x.2-h.e.τ x.1

lemma distance_c (h : Pair W c v) : ContDiffAt ℝ 1 (distanceTo h) tip :=
  contDiffAt_snd.sub ((h.e.smooth.of_le (by norm_num)).comp tip (f := Prod.fst) contDiffAt_fst)

lemma distance_lim (h : Pair W c v) : Tendsto (distanceTo h) (𝓝 tip) (𝓝 0) := by
  have ht := (distance_c h).continuousAt.tendsto
  rw [show distanceTo h tip = 0 by simp [distanceTo,h.e.ref]] at ht
  exact ht

lemma attenuation_bound (h : Pair W c v) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝 ((0:ℝ),tip), h.e.edge u.2.1 < u.2.2 →
      |distanceTo h u.2 * paramD (attenuation h) u.1 u.2| ≤ C := by
  obtain ⟨D,hD,y,hy,hp,hh⟩ := control_strip h
  have hc := partial_c ((attenuation_c h hp).of_le (by norm_num : (1:ℕ∞ω) ≤ 2))
  obtain ⟨A,hA,ha⟩ := bounded_near hc
  have h₁ : Tendsto (fun u : ℝ × Foot => (u.1,u.2.1,y)) (𝓝 (0,tip)) (𝓝 (0,origin,y)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds tendsto_const_nhds)
  have h₂ : Tendsto (fun u : ℝ × Foot => (u.1,u.2.1)) (𝓝 (0,tip)) (𝓝 (0,origin)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  refine ⟨A+D,add_pos hA hD,?_⟩
  filter_upwards [h₁.eventually ha,h₂.eventually hh,
    (continuous_snd.snd.tendsto ((0:ℝ),tip)).eventually (gt_mem_nhds hy),
    (continuous_snd.tendsto ((0:ℝ),tip)).eventually
      ((distance_lim h).eventually (gt_mem_nhds one_pos))] with u hu hv ht hd he
  obtain ⟨h₀,hτ⟩ := max_lt_iff.mp he
  have hb := pole_bound (f := fun t => paramD (attenuation h) u.1 (u.2.1,t))
    hD.le hτ ht.le (fun t hh => hv t ⟨h₀.le.trans hh.1,hh.2⟩ (he.trans_le hh.1))
  have hw : 0 < distanceTo h u.2 := sub_pos.mpr hτ
  rw [abs_mul,abs_of_pos hw]
  apply (mul_le_mul_of_nonneg_left hb hw.le).trans
  rw [mul_add,show u.2.2-h.e.τ u.2.1 = distanceTo h u.2 from rfl,mul_div_cancel₀ D hw.ne']
  exact add_le_add_left ((mul_le_mul hd.le hu (abs_nonneg _) one_pos.le).trans
    (by rw [one_mul])) _

end CrossZero.Cusp
