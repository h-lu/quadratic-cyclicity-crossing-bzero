module

public import CrossZero.MovingSegment
public import CrossZero.Projection

@[expose] public section

/-! A uniform comparison at equal fractions of the two actual times
of flight. Includes the endpoints and allows all five coefficients to move. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

def trajectory (x : Initial) (T : ℝ) : ℝ → Plane := by
  classical
  exact if h : ∃ γ, Segment x.1 γ T ∧ γ 0 = x.2 then h.choose else fun _ => x.2

theorem trajectory_eq {x : Initial} {T : ℝ} {γ : ℝ → Plane}
    (h : Segment x.1 γ T) (hz : γ 0 = x.2) (t) (ht : t ∈ Icc 0 T) :
    trajectory x T t = γ t := by
  have he : ∃ η, Segment x.1 η T ∧ η 0 = x.2 := ⟨γ,h,hz⟩
  rw [trajectory,dite_eq_left he]
  exact he.choose_spec.1.unique h (he.choose_spec.2.trans hz.symm) ht ht

theorem Segment.compare {x : Initial} {T : ℝ} {γ : ℝ → Plane}
    (h : Segment x.1 γ T) (hz : γ 0 = x.2) (ht : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : Initial × ℝ in 𝓝 (x,T), ∀ b ∈ Icc (0:ℝ) 1,
      dist (poincareEmbed (trajectory y.1 y.2 (b*y.2))) (poincareEmbed (γ (b*T))) < ε := by
  obtain ⟨l,r,hl,hr,u,Φ,_,he⟩ := h.flow ht hz
  let ψ (y : Initial × ℝ) (b : ℝ) := Φ.flow y.1 (b*y.2)
  have hu : ∀ᶠ y in 𝓝 (x,T), ∀ b ∈ Icc (0:ℝ) 1,
      dist (poincareEmbed (ψ y b)) (poincareEmbed (γ (b*T))) < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have ht' := along_unit ht.le hb
    have h₀' : ContinuousAt (fun v : (Initial × ℝ) × ℝ => (v.2*v.1.2,v.1.1)) ((x,T),b) :=
      (continuous_snd.mul continuous_fst.snd).prodMk continuous_fst.fst |>.continuousAt
    have h₁ : ContinuousAt (fun v : (Initial × ℝ) × ℝ => ψ v.1 v.2) ((x,T),b) :=
      (Φ.flow_joint_contDiffAt _ ⟨hl.trans_le ht'.1,ht'.2.trans_lt hr⟩).continuousAt.tendsto.comp
        h₀'.tendsto
    have hmul : ContinuousAt (fun v : (Initial × ℝ) × ℝ => v.2*T) ((x,T),b) := by fun_prop
    have h₂ : ContinuousAt (fun v : (Initial × ℝ) × ℝ => γ (v.2*T)) ((x,T),b) :=
      (h _ ht').continuousAt.tendsto.comp hmul.tendsto
    have hc := (continuous_poincareEmbed.continuousAt.comp h₁).dist
      (continuous_poincareEmbed.continuousAt.comp h₂)
    have h₀ : dist (poincareEmbed (ψ (x,T) b)) (poincareEmbed (γ (b*T))) < ε := by
      change dist (poincareEmbed (Φ.flow (x.1,x.2) (b*T))) _ < _
      rwa [he _ ht',dist_self]
    exact hc.eventually (gt_mem_nhds h₀)
  have hi : Tendsto Prod.fst (𝓝 (x,T)) (𝓝 x) := continuousAt_fst
  filter_upwards [hu,hi.eventually Φ.flow_zero,hi.eventually Φ.flow_hasDerivAt,
    (continuous_snd.tendsto (x,T)).eventually (Ioo_mem_nhds ht hr)] with y hy hz' hd hs b hb
  have hseg : Segment y.1.1 (Φ.flow y.1) y.2 :=
    fun s h' => hd s ⟨hl.trans_le h'.1,h'.2.trans_lt hs.2⟩
  rw [trajectory_eq (x := y.1) hseg hz' _ (along_unit hs.1.le hb)]
  exact hy _ hb

namespace Params
variable {p : Params} {σ Q ε : ℝ}
def arc (p : Params) (σ Q b : ℝ) : Plane :=
  trajectory (init σ (p,Q)) (p.shot σ Q).1 (b*(p.shot σ Q).1)

theorem transShot.compare (h : p.transShot σ Q) (hε : 0 < ε) :
    ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), ∀ b ∈ Icc (0:ℝ) 1,
      dist (poincareEmbed (v.1.arc σ v.2 b)) (poincareEmbed (p.arc σ Q b)) < ε := by
  obtain ⟨ht,_,γ,hγ,hz,_⟩ := h.hits
  have hc := (init_smooth (p := p) σ h.1).continuousAt.prodMk_nhds
    h.smooth.1.fst.continuousAt
  filter_upwards [hc.eventually (Segment.compare (x := init σ (p,Q)) hγ hz ht hε)] with v hv b hb
  unfold arc
  rw [trajectory_eq (x := init σ (p,Q)) hγ hz _ (along_unit ht.le hb)]
  exact hv _ hb

end Params
end CrossZero
