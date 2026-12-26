module

public import CrossZero.PeakPhysical
public import CrossZero.BandDirection

@[expose] public section

/-! The full window with bounded physical products includes
turns arbitrarily close to the upper saddle. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc

def Window (C : ℝ) (p : Params) (Q : ℝ) := |p.α*Real.sqrt Q| ≤ C ∧ p.k*Q ≤ C

variable {ι : Type*} {U : Ultrafilter ι} {p : ι → Params} {u : ι → ℝ} {C : ℝ}

lemma high_force {F : Filter ι} (hp : Tendsto p F (𝓝 0)) (hu : Tendsto u F atTop) :
    ∀ᶠ i in F, (p i).regular (u i) → -1 < (p i).k*u i := by
  let f (x : Params × ℝ) :=
    1-x.1.α*x.1.δ-x.1.b*x.1.δ*x.2+x.1.B*x.1.δ^2*x.2^2
  have hc : ContinuousAt f (0,0) := by unfold f Params.α Params.δ Params.b Params.B;fun_prop
  have hn : 0 < f (0,0) := by norm_num [f,Params.δ]
  filter_upwards [(hp.prodMk_nhds (tendsto_inv_atTop_zero.comp hu)).eventually
    (hc.eventually (lt_mem_nhds hn))] with i hi hr
  change 0 < 1-(p i).α*(p i).δ-(p i).b*(p i).δ*(u i)⁻¹+
    (p i).B*(p i).δ^2*((u i)⁻¹)^2 at hi
  rw [inv_pow,← div_eq_mul_inv,← div_eq_mul_inv] at hi
  have hh := hr.2
  rw [Params.Gq,G] at hh
  apply lt_of_mul_lt_mul_right _ hr.1.le
  linarith

theorem Window.select (hp : Tendsto p (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop)
    (h : ∀ᶠ i in (U : Filter ι), Window C (p i) (u i) ∧ (p i).regular (u i)) :
    (∃ a k, Finite (U : Filter ι) p (fun i => inverse (u i)) u a k 1) ∨
      (∃ a, Peak.Limit (U : Filter ι) p (fun i => inverse (u i)) u a) := by
  obtain ⟨a,_,ha⟩ := ultra_limit (isCompact_Icc (a := -C) (b := C))
    (f := fun i => (p i).α*Real.sqrt (u i)) (h.mono fun _ hi => abs_le.mp hi.1.1)
  obtain ⟨k,hk,ht⟩ := ultra_limit (isCompact_Icc (a := -1) (b := C))
    (f := fun i => (p i).k*u i) ((h.and (high_force hp hu)).mono fun _ hi =>
      ⟨(hi.2 hi.1.2).le,hi.1.1.2⟩)
  have hh := hu.eventually (eventually_gt_atTop 0)
  have hm := hh.mono (fun _ hi => inverse_pos hi)
  have h₁ : Tendsto (fun i => (p i).α/inverse (u i)) (U : Filter ι) (𝓝 a) := by
    simpa only [inverse,div_inv_eq_mul] using ha
  have h₂ : Tendsto (fun i => (p i).k/(inverse (u i))^2) (U : Filter ι) (𝓝 k) := by
    refine ht.congr' ?_
    filter_upwards [hh] with i hi
    rw [inverse_sq hi,div_inv_eq_mul]
  have h₃ : Tendsto (fun i => (inverse (u i))^2*u i) (U : Filter ι) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh] with i hi
    rw [inverse_sq hi,inv_mul_cancel₀ hi.ne']
  rcases hk.1.eq_or_lt with he|he
  · subst k
    exact Or.inr ⟨a,hp,inverse_small.comp hu,hm,h₁,h₂,h₃⟩
  exact Or.inl ⟨a,k,hp,inverse_small.comp hu,hm,h₁,h₂,h₃,one_pos,by unfold base;linarith⟩

def Control (N : ℕ) (p : Params) (Q : ℝ) :=
  (p.passes Q ↔ p.openTurn Q) ∧
    (p.root Q → |p.δ| ≤ (inverse Q)^N * p.phaseDefect)

theorem windows (C : ℝ) (N : ℕ) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)),
      Window C z.1 z.2 ∧ z.1.regular z.2 → Control N z.1 z.2 := by
  apply by_ultra_on
  intro U hU hv
  rcases Window.select (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU) hv with
    ⟨_,_,s⟩|⟨_,s⟩
  · exact (s.opens.mono fun _ hi => hi.2).and (s.drift N)
  exact ((s.opens.and hv).mono fun _ hi => hi.1 hi.2.2).and (s.drift N)

theorem uniform_control (C : ℝ) (N : ℕ) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), ∀ Q : ℝ, M < Q →
      Window C p Q → p.regular Q → Control N p Q := by
  obtain ⟨A,hA,B,hB,hs⟩ := mem_prod_iff.mp (windows C N)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hA] with p hp Q hQ hw hh
  exact hs (a := (p,Q)) ⟨hp,hm _ ((le_max_right ..).trans hQ.le)⟩ ⟨hw,hh⟩

end CrossZero.UpperArc
