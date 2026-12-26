module

public import CrossZero.PathOrdinary

@[expose] public section

/-! Passage for all heights below a fixed positive distance from
the moving saddle. The slow coefficients scale with the very same
normalization used to take the limit of the upper coefficients. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
variable {ι : Type*} {U : Ultrafilter ι} {R G V H : ι → ℝ}

def path (c : ℝ) (R G V : ι → ℝ) (i : ι) := vary c (G i) (V i) (R i)

lemma path_t {F : Filter ι} (c : ℝ) (hr : Tendsto R F (𝓝 0))
    (hg : Tendsto G F (𝓝 g)) (hv : Tendsto V F (𝓝 v)) :
    Tendsto (path c R G V) F (𝓝 0) := by
  have ht : ContinuousAt (fun x : ℝ × ℝ × ℝ => vary c x.2.1 x.2.2 x.1) (0,g,v) := by
    unfold vary params;fun_prop
  have h := ht.tendsto.comp (hr.prodMk_nhds (hg.prodMk_nhds hv))
  unfold path
  simpa only [vary_zero,Function.comp_def] using h

lemma passage_high (hc : 0 < c) (he : 0 < ε) (hr : Tendsto R (U : Filter ι) (𝓝[>] 0))
    (hg : Tendsto G (U : Filter ι) (𝓝 g)) (hv : Tendsto V (U : Filter ι) (𝓝 v))
    (hu : Tendsto H (U : Filter ι) atTop) (hg' : -(1/16) ≤ g)
    (hb : ∀ᶠ i in (U : Filter ι), Band 1 ε (path c R G V i) (H i)) :
    ∀ᶠ i in (U : Filter ι), (path c R G V i).openTurn (H i) := by
  obtain ⟨a,k,f⟩ := Band.finite he (path_t c (hr.mono_right nhdsWithin_le_nhds) hg hv) hu hb
  have ha : 0 ≤ a := ge_of_tendsto f.tilt
    (((hr.eventually self_mem_nhdsWithin).and f.pos).mono fun i hi =>
      (div_pos (mul_pos hc (show 0 < R i from hi.1)) hi.2).le)
  have hk : k = -a^2 := by
    apply tendsto_nhds_unique f.force
    refine (f.tilt.pow 2).neg.congr' (Eventually.of_forall ?_)
    intro i
    simp [path,vary,params,Params.k,Params.α,div_pow,neg_div]
  subst k
  have ht : Tendsto (fun i => (path c R G V i).b / inverse (H i)) (U : Filter ι)
      (𝓝 (-μ*a)) := by
    refine (f.tilt.const_mul (-μ)).congr' (Eventually.of_forall ?_)
    intro i
    simp only [path,vary,params,Params.b,Params.α,mul_div_assoc]
  have hx : Tendsto (fun i => (path c R G V i).B / inverse (H i)^2) (U : Filter ι)
      (𝓝 (a^2*g)) := by
    refine ((f.tilt.pow 2).mul hg).congr' (Eventually.of_forall ?_)
    intro i
    simp only [path,vary,params,Params.B,Params.α,div_pow,div_mul_eq_mul_div]
  exact (f.ordinary ht hx (path_ordinary f.regular ha hg')).mono fun _ hi => hi.1

lemma bounded_turn (hc : 0 < c) (hr : Tendsto R (U : Filter ι) (𝓝[>] 0))
    (hg : Tendsto G (U : Filter ι) (𝓝 g)) (hv : Tendsto V (U : Filter ι) (𝓝 v))
    (hu : Tendsto H (U : Filter ι) (𝓝 Q)) (hq : 64 ≤ Q) :
    ∀ᶠ i in (U : Filter ι), (path c R G V i).openTurn (H i) ∧ 0 < (path c R G V i).f (H i) := by
  have ht := (hg.prodMk_nhds (hv.prodMk_nhds hu)).prodMk_nhds (hr.mono_right nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (finite_pos hc g v hq),hr.eventually self_mem_nhdsWithin]
    with i hi hp
  exact hi hp

end CrossZero.Transition
