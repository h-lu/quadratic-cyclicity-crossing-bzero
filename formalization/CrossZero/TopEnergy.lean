module

public import CrossZero.UpperFlight

@[expose] public section

/-! The energy at an upper turn is controlled by the energy on the
incoming section, with equality in the reversible field. -/
noncomputable section
open Filter Set Topology Real
namespace CrossZero.Saddle
open Power.Negative

variable {d α Q : ℝ} {z : Plane}

lemma FromTop.energy_bound (h : Power.Negative.small d)
    (hf : FromTop (tilt d α) z Q) :
    (0 ≤ α → Q^d*(Q-top d) ≤ energy d z.1 (q z)) ∧
    (α = 0 → Q^d*(Q-top d) = energy d z.1 (q z)) := by
  obtain ⟨T,hT,γ,hγ,h0,h1,hp⟩ := hf
  let E := fun t => energy d (γ t).1 (q (γ t))
  let D := fun t => (-1:ℝ)*(1+d)*α*(q (γ t))^d*q (γ t)*(γ t).1^2
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt E (D t) t :=
    energy_along h (hγ t ht) (hp t ht).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope E D hT
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have e1 : E T = Q^d*(Q-top d) := by
    unfold E
    rw [h1,energy,q_upperTurn]
    simp [upperTurn,show (tilt d α).δ = 0 from rfl,arc_eq h]
  have e0 : E 0 = energy d z.1 (q z) := by unfold E; rw [h0]
  rw [e1,e0,sub_zero,eq_div_iff hT.ne'] at he
  constructor
  · intro ha
    have hq := (hp _ (Ioo_subset_Icc_self ht)).1
    have hdp := h.1
    have he' : D t ≤ 0 := by
      unfold D
      rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_mul]
      exact neg_nonpos.mpr (by positivity)
    linarith [mul_nonpos_of_nonpos_of_nonneg he' hT.le]
  · intro ha
    have he' : D t = 0 := by simp [D,ha]
    rw [he',zero_mul] at he
    exact sub_eq_zero.mp he.symm

lemma FromTop.energy_eq (h : Power.Negative.small d) (hf : FromTop (ref d) z Q) :
    Q^d*(Q-top d) = energy d z.1 (q z) :=
  (FromTop.energy_bound (α := 0) h hf).2 rfl

lemma FromTop.pos {p : Params} (hf : FromTop p z Q) : 0 < Q := by
  obtain ⟨T,hT,γ,hγ,h0,h1,hp⟩ := hf
  have h := (hp T (right_mem_Icc.mpr hT.le)).1
  rwa [h1,q_upperTurn] at h

namespace Form
variable (c : Form d)

lemma on_line : ∀ᶠ z in 𝓝 (origin d), z.1.δ = 0 →
    c.back z = (z.2.1 + c.f (z.1,z.2.2), z.2.2-1) := by
  have ht : Tendsto (fun z : State => (z.1,c.xx z)) (𝓝 (origin d)) (𝓝 (ref d,-rad d)) := by
    rw [← c.xx0]
    exact continuousAt_fst.prodMk c.xxc.continuousAt
  filter_upwards [c.right,ht.eventually c.exact_line] with z hz he hδ
  have h1 : c.xx z - c.f (z.1,c.vv z) = z.2.1 := congrArg (fun v : State => v.2.1) hz
  have h2 : c.vv z - c.g (z.1,c.xx z) = z.2.2 := congrArg (fun v : State => v.2.2) hz
  rw [he hδ,sub_zero] at h2
  rw [h2] at h1
  rw [Chart.back,h2,sub_eq_iff_eq_add.mp h1]

lemma enter_smooth : ∀ᶠ W in 𝓝 (0:ℝ), ContDiffAt ℝ 10 (c.enter W) (ref d,0) ∧
    ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), z.1.δ = 0 →
      c.enter W z = (z.2 + c.f (z.1,W*exp (-c.H z)), W*exp (-c.H z)-1) := by
  have ht : Tendsto (fun W => (ref d,(0:ℝ),W)) (𝓝 (0:ℝ)) (𝓝 (origin d)) :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [ht.eventually (c.backC.eventually (by norm_num)),
    ht.eventually (eventually_eventually_nhds.mpr c.on_line)] with W hc he
  let g := fun z : Params × ℝ => (z.1,z.2,W*exp (-c.H z))
  have hg : ContDiffAt ℝ 10 g (ref d,0) := contDiffAt_fst.prodMk
    (contDiffAt_snd.prodMk (contDiffAt_const.mul c.Hc.neg.exp))
  have eg : g (ref d,0) = (ref d,0,W) := by simp [g,c.H0]
  rw [← eg] at hc he
  exact ⟨(hc.of_le (by norm_num : (10:WithTop ℕ∞) ≤ 12)).comp _ (f := g) hg,
    hg.continuousAt.eventually he⟩

end Form

end CrossZero.Saddle
