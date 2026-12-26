module

public import CrossZero.ProjectionTest

@[expose] public section

/-! Recover a single strict orientation in physical height,
also at the transition from a finite saddle to infinity. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)
variable {ε l r β γ : ℝ} {ι : Type*} {F : Filter ι}
  {P : ι → Params} {Z : ι → Zoom} {H U X L : ι → ℝ}
open Escape

lemma call_positive [NeBot F] (s : Escape F P H X 1 0) (hz : Peak.Represents F P H c Z)
    (hb : Tendsto (fun i => (P i).b/H i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(H i)^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, SmallDrift (P i))
    (ho : ∀ᶠ i in F, OpenSpan (P i) (X i) (U i))
    (hx : ∀ᶠ i in F, (P i).D 1 (X i) = 0) (ht : h.PositiveTesting F Z) :
    ∀ᶠ i in F, (P i).directed (X i) := by
  obtain ⟨R,A,T,ht⟩ := ht
  obtain ⟨ε,⟨hk,ht'⟩,hε⟩ := (((h.covered s hz ho).and (all_small ht)).and
    self_mem_nhdsWithin).exists
  obtain ⟨r,⟨hr,hp⟩,hr'⟩ := (((h.present_cuts s hz hε).and (s.corner_cuts ho)).and
    self_mem_nhdsWithin).exists
  obtain ⟨r',hp',hr'₁,hr'₂⟩ := ((s.corner_cuts ho).and (Ioo_mem_nhdsGT hr')).exists
  have hα : ∀ᶠ i in F, 0 ≤ (P i).α := by
    filter_upwards [s.tilt.eventually (lt_mem_nhds one_pos),s.pos] with i ha hp
    exact (((div_pos_iff.mp ha).resolve_right (fun h => h.2.not_ge hp.le)).1).le
  have hreg {r : ℝ} (hr : 0 < r) : Regular 0 (1/r) := ⟨one_div_pos.mpr hr,by simp [base]⟩
  have hc := (s.finite_cut (hreg hr')).general_cut (s.finite_cut (hreg hr'₁))
    (one_div_lt_one_div_of_lt hr'₁ hr'₂) hb hg hp hp' hα (hd.mono fun _ hi => hi.simple)
  filter_upwards [hk,ht',hr,hc,earlier s r,ho,hx] with i hi ht hr hc he ho hx
  obtain ⟨hk,hu,hf⟩ := hi
  obtain ⟨l,hl,y,hy,w,hw,hl',hw',hy'⟩ := hk.connect hu hr he
  rw [← hf,← hl'] at ho
  rw [← hf,← hw'] at hx
  rw [← hf,← hy'] at hc
  rw [Params.directed,← hf,← hw']
  apply (hk.span hl hy ho.right.passes hw hx hc).oriented (ρ := R i) (F := A i) (T := T i)
  intro x hx
  exact ht x ⟨(le_max_left ..).trans_lt (hl.1.trans_le hx.1),hx.2.trans_lt hy.2⟩
    (hk.valid hl hy ho.right.passes hx)

end Pair
end CrossZero.UpperArc.Corner

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L x : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Corner
namespace Escape
variable (s : Escape F P (fun i => (P i).α) x 1 0)
include s

theorem outer_directed (q : FarScale F P (fun i => (P i).α) L β)
    (hn : ∀ᶠ i in F, (P i).n < 3)
    (ho : ∀ᶠ i in F, OpenSpan (P i) (x i) (u i)) :
    ∀ᶠ i in F, (P i).directed (x i) := by
  obtain ⟨M,_,b,W,he⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  let Z := Peak.family c L (fun i => (P i).α) P
  have hr : Peak.Represents F P (fun i => (P i).α) c Z := Peak.represents g.scale q.pos
  have ht := s.scale_limit c q.small q.ratio q.slow
    (tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm))
  have ha : ∀ᶠ y in Peak.Inside F, g.valid (Peak.sampled Z y) → g.outerRow (Peak.sampled Z y) :=
    (Peak.sampled_lim ht).eventually
      (g.outer (p := ((0,1),(0,β),(1,0))) rfl rfl rfl rfl rfl)
  have hs : ∀ᶠ y in Peak.Inside F, g.outerF (Peak.sampled Z y) <
      g.outerF (Peak.atTime (Z y.1) 0) := by
    have hi := ((ht.comp (tendsto_fst (g := 𝓝 (0:ℝ)))).prodMk_nhds tendsto_snd).mono_left
      (Peak.inside_le (F := F))
    exact Peak.inside_time.mp (hi.eventually
      (g.outer_decreases (p := ((0,1),(0,β),(1,0))) rfl rfl rfl rfl rfl))
  obtain ⟨ε,hb,hf⟩ := ((g.covered s hr ho).and (Pair.all_small (ha.and hs))).exists
  filter_upwards [hb,hf,ho,s.far_phase le_rfl q,s.pos,g.physical_start s hr hn]
    with i hi hh hu hB hp h₀
  obtain ⟨hb,⟨l,hl,t,ht,hl',ht',he⟩,hf⟩ := hi
  have hφ : 0 < (P i).signedPhase := mul_pos hp (sub_pos.mpr hB)
  have hg : g.outerF (Peak.atTime (Z i) 0) ≤ 0 := by
    rw [Pair.outerF,h₀.1,zero_mul,add_zero]
    exact neg_nonpos.mpr (h₀.2 hφ)
  rw [← hf,← hl'] at hu
  have hh' := hh t ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩
  have hv := hb.valid hl ht hu.right.passes (right_mem_Icc.mpr he)
  have hd := (hh'.1 hv).1.neg (hh'.2.trans_le hg)
  rw [Params.directed]
  apply mul_neg_of_pos_of_neg hφ
  rw [← hf,← ht']
  exact hd

end Escape
end CrossZero.UpperArc

namespace CrossZero.UpperArc.Corner
open Horizontal
variable {ι : Type} {V : Ultrafilter ι} {P : ι → Params} {x u : ι → ℝ}

theorem directed (s : Escape (V : Filter ι) P (fun i => (P i).α) x 1 0)
    (hn : ∀ᶠ i in (V : Filter ι), (P i).n < 3)
    (he : ∀ᶠ i in (V : Filter ι), SmallDrift (P i) ∧ OpenSpan (P i) (x i) (u i) ∧
      (P i).D 1 (x i) = 0) :
    ∀ᶠ i in (V : Filter ι), (P i).directed (x i) := by
  have hB : Tendsto (fun i => (P i).B) V (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) V (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hd := he.mono fun _ hi => hi.1
  have ho := he.mono fun _ hi => hi.2.1
  have hx := he.mono fun _ hi => hi.2.2
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := V) s.small hb hB s.pos
  rcases q.nonneg.eq_or_lt with hm|hm
  · obtain ⟨r,hpass,hr⟩ := ((s.corner_cuts ho).and self_mem_nhdsWithin).exists
    have hf := s.finite_cut (t := r) ⟨one_div_pos.mpr hr,by simp [base]⟩
    have hg := hf.dominant_pos q hm.symm hpass
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hg
    exact s.outer_directed ⟨h₁,h₂,h₃,h₄⟩ hn ho
  obtain ⟨h₁,h₂⟩ := q.positive hm
  obtain ⟨M,_,b,W,hw⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := hw.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  obtain ⟨Y,hy,hz⟩ := Pair.decode s h₁ h₂ hd g.scale
  exact g.call_positive s hz h₁ h₂ hd ho hx (g.positive_test s hn hy hz)

end CrossZero.UpperArc.Corner
