module

public import CrossZero.CuspPeakTest

@[expose] public section

/-! Selection of one physical bottom scale. A stationary triple
cannot have a dominant horizontal parameter at a finite upper saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {K : Set BasePoint} {N J : ℕ} {b : Chart K (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {P : ι → Params} {h L u : ι → ℝ} {m β γ : ℝ} {V : Ultrafilter ι}

structure Sizes (F : Filter ι) (P : ι → Params) (h L : ι → ℝ) (m β γ : ℝ) : Prop where
  small : Tendsto L F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < L i
  mass : Tendsto (fun i => h i/L i) F (𝓝 m)
  slow : Tendsto (fun i => (P i).b/L i) F (𝓝 β)
  second : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ)
  cases : (m = 1 ∧ L = h) ∨ (m = 0 ∧ γ = 1 ∧ FarScale F P h L β)

lemma Sizes.mode (q : Sizes F P h L m β γ) : SlowScale F P h L m γ := by
  rcases q.cases with ⟨hm,rfl⟩|⟨hm,hg,hf⟩
  · exact Or.inl ⟨hm,q.pos.mono fun _ hi => div_self hi.ne'⟩
  exact Or.inr ⟨hm,hg,hf.unit⟩

lemma Batch.sizes (s : Batch (V : Filter ι) P u) (e : Endpoint (V : Filter ι) P h u) :
    ∃ L m β γ, Sizes (V : Filter ι) P h L m β γ := by
  have hs : Tendsto h (V : Filter ι) (𝓝 0) ∧ ∀ᶠ i in (V : Filter ι), 0 < h i := by
    rcases e with ⟨_,he⟩|⟨_,he⟩ <;> exact ⟨he.small,he.pos⟩
  rcases s.bottom e with ⟨β,γ,hb,hg⟩|⟨L,β,q⟩
  · exact ⟨h,1,β,γ,hs.1,hs.2,tendsto_const_nhds.congr'
      (hs.2.mono fun _ hi => (div_self hi.ne').symm),hb,hg,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨L,0,β,1,q.small,q.pos,q.ratio,q.slow,
    tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm),Or.inr ⟨rfl,rfl,q⟩⟩

lemma Batch.peak_ratios (s : Batch (V : Filter ι) P u) (e : Limit (V : Filter ι) P h u a)
    (q : Sizes (V : Filter ι) P h L m β γ) (c : ℝ) :
    Ratios (V : Filter ι) (family c L h P) (tiltOf P h) ((m,a),(-1,β),(γ,0)) 1 a := by
  have hd := s.drift.mono fun _ hi => hi.simple.2
  rcases physical_ratio e.pos q.pos s.tilt (s.drift.mono fun _ hi => hi.1)
    with ⟨ha,_,hβ⟩|⟨ha,hβ⟩
  · exact e.norm_ratios c q.small q.pos q.mass q.slow q.second ha hβ hd
  have hr := e.dominant_signed_full q.small q.pos q.mass q.slow q.second q.mode ha hβ hd
    (s.triple.mono fun _ hi => ⟨hi.1.1,hi.1.passes,hi.2.2.1⟩)
  obtain ⟨_,hi,hj⟩ := (hr.and s.triple).exists
  have hx := hi.1
  rw [hj.2.2.2,mul_zero] at hx
  exact hx.false.elim

lemma sampled_ratios (s : Ratios F Z ρ p j r) (ht : Tendsto T F (𝓝 0)) :
    Ratios F (fun i => atTime (Z i) (T i)) ρ p j r :=
  ⟨s.lim.fst_nhds.prodMk_nhds (s.lim.snd_nhds.fst_nhds.prodMk_nhds ht),
    s.force,s.drift,s.base,s.positive,s.scale,s.tilt,s.slow,s.small⟩

end CrossZero.Cusp
