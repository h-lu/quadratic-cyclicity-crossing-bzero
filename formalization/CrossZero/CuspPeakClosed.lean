module

public import CrossZero.CuspCenters

@[expose] public section

/-! A triple in the finite upper saddle regime cannot accumulate
on a terminal orbit within the open three-cycle sector. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

variable {H : Record → ℝ}

lemma Nest.peak (s : Nest U V) (e : Limit (U.bind V : Filter Record) Prod.fst H level a) :
    ∀ᶠ i in (U : Filter Record), Retained i := by
  obtain ⟨L,m,β,γ,q⟩ := s.batch.sizes (Or.inl ⟨a,e⟩)
  obtain ⟨_,_,b,w,hp⟩ := pair a 0
  obtain ⟨c,hc⟩ := hp.exists
  obtain ⟨_,hj⟩ := hc.exists
  obtain ⟨_,f,g,hm⟩ := hj.exists
  let p : Settings := ((m,a),(-1,β),(γ,0))
  let A := peakPoint f L H Prod.fst level
  have hr : Ratios (U.bind V : Filter Record) A (tiltOf Prod.fst H) p 1 a :=
    sampled_ratios (s.batch.peak_ratios e q c) (e.clock_limit f)
  have hs := s.batch.peak_points e q f g
  obtain ⟨B,ht,M,hi⟩ := s.limits (c := c) hr.lim (hs.mono fun _ hu =>
    ⟨hu.pos,(peak_pass hu.both hu.pos).1.2.1,hu.field⟩)
  have hn := fixed_peak_sign ht (hi.mono fun _ hu => hu.2) (inner_modes q hi fun _ => rfl) f g
  obtain ⟨ε,hε,hb⟩ := peak_band (p := p) rfl rfl f g M
  obtain ⟨C,hC,hg⟩ := peak_gap hr hm
  have hv : ∀ᶠ i in (U.bind V : Filter Record), PeakPoint f g (A i) i.1 (level i) ∧
      PeakBand f g M ε (A i) ∧ (A i).2.2 < ε := by
    filter_upwards [hs,hr.lim.eventually hb,hr.lim.snd_nhds.snd_nhds.eventually
      (gt_mem_nhds hε)] with i hu hh ht'
    exact ⟨hu,hh hu.both.left.good.valid.ready.ratio,ht'⟩
  have hd : ∀ᶠ i in (U.bind V : Filter Record), BoundPeak f C (A i) ∧ 0 < f.reduced (A i) := by
    filter_upwards [hs,hg] with i hu hh
    exact ⟨bound_peak hu.both hu.pos hu.num hh,f.reduced_pos hu.pos hu.both.left⟩
  filter_upwards [hi,hn,nested.mp hv,nested.mp hd,
    ht.eventually (peak_stop (p := p) rfl rfl f hC),
    ht.eventually (peak_wall (p := p) rfl rfl f g),ht.eventually hb,
    ht.eventually (peak_side (p := p) rfl rfl f),
    (rev_lim ht).eventually (peak_side (p := p.flip) (by simp [p,Settings.δ]) rfl g),
    (zoom_lim ht rfl).fst_nhds.eventually (gentle_near b f.exit.scale a (-1)),
    ht.snd_nhds.snd_nhds.eventually (gt_mem_nhds hε)]
    with i ⟨h₁,h₂⟩ hsign hv' hd' hstop hw hb' hl hr' hm' ht'
  exact peak_retain h₁ h₂
    ⟨hl h₂.pos h₂.mass,hr' h₂.pos h₂.mass,hm' h₂.scaled,hsign⟩
    (hb' h₂.scaled) hv' ht'
    (fun he => hstop h₂.pos (h₂.tilt f.exit.scale) he A _ h₁.index hd') hw

end CrossZero.Cusp
