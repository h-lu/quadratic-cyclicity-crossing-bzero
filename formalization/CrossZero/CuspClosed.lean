module

public import CrossZero.CuspCornerRetain

@[expose] public section

/-! Relative closedness of the actual triple-root locus with a
reciprocal coordinate for the turning height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

lemma Nest.corner (s : Nest U V)
    (e : Escape (U.bind V : Filter Record) Prod.fst (alphaScale Prod.fst) level 1 0) :
    ∀ᶠ i in (U : Filter Record), Retained i := by
  obtain ⟨L,m,β,γ,q⟩ := s.batch.sizes (Or.inr ⟨rfl,e⟩)
  obtain ⟨_,_,b,W,hw⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := hw.exists
  obtain ⟨v,⟨h⟩⟩ := hc.exists
  obtain ⟨T,hz,hs⟩ := s.batch.corner_points e q h
  let p : Settings := ((m,1),(0,β),(γ,0))
  let A := cornerPoint c L (alphaScale Prod.fst) Prod.fst T
  have hp : ∀ᶠ i in (U.bind V : Filter Record), 0 < (A i).1 ∧ 0 < (A i).2.1.m ∧
      UpperArc.field c (A i) = i.1 := by
    filter_upwards [hs] with i hi
    have hr := hi.state.valid.1.1
    exact ⟨hr,pos_of_mul_pos_right hi.state.valid.1.2.1 hr.le,hi.field⟩
  obtain ⟨B,ht,M,hi⟩ := s.limits hz hp
  have hn := fixed_corner_sign h ht (hi.mono fun _ hu => hu.2) (inner_modes q hi fun _ => rfl)
  obtain ⟨ε,hε,hb⟩ := corner_band (p := p) h rfl rfl rfl M
  have hv : ∀ᶠ i in (U.bind V : Filter Record), CornerPoint h (A i) i.1 (level i) ∧
      CornerBand h (A i) M ε ∧ (A i).2.2 < ε := by
    filter_upwards [hs,hz.eventually hb,hz.snd_nhds.snd_nhds.eventually (gt_mem_nhds hε)]
      with i hu hh ht'
    exact ⟨hu,hh hu.state.valid.1.1 hu.state.valid.1.2.1,ht'⟩
  filter_upwards [hi,hn,nested.mp hv,nested.mp e.pos,ht.eventually hb,
    ht.eventually (corner_limit (p := p) h rfl rfl rfl),
    ht.eventually (corner_boundary (p := p) h rfl rfl rfl),
    ht.eventually (corner_feet (p := p) h rfl rfl rfl),
    ht.eventually (corner_wall (p := p) h rfl rfl rfl),
    ht.snd_nhds.snd_nhds.eventually (gt_mem_nhds hε)]
    with i ⟨h₁,h₂⟩ hsign hv' hα hb' hlim hbd hf hw' ht'
  have ha : (zoom (B i)).1.a = 1 :=
    tendsto_nhds_unique_of_eventuallyEq h₁.index.snd_nhds.fst_nhds.fst_nhds.snd_nhds
      tendsto_const_nhds (hα.mono fun _ hu => div_self hu.ne')
  have hl := hlim A _ h₁.index (hv'.mono fun _ hu => hu.1.state)
  have hy := hbd h₂.pos h₂.scaled ha (h₂.field.symm ▸ h₂.row) hl
  exact corner_retain h₁ h₂ ⟨hy,hf h₂.pos h₂.mass,hsign⟩ (hb' h₂.pos h₂.scaled) hv' ht' hw'

theorem closed_high : ClosedHigh := by
  have ht : ∀ᶠ i in 𝓝 (0:Record), Realization.Row i.1 ∧ i ∈ closure records → Retained i := by
    apply by_ultra_on
    intro U hu he
    obtain ⟨V,s⟩ := nest_of_closure hu he
    rcases s.batch.select with ⟨_,h⟩|h
    · exact s.peak h
    exact s.corner h
  exact ht.mono fun _ hi hr he => hi ⟨hr,he⟩

end CrossZero.Cusp
