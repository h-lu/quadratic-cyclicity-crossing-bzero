module

public import CrossZero.TripleEdge

@[expose] public section

/-! Every regular high turn of every selected field is open on
both sides. No hypothesis on the size of the gap relative to the
other small parameters is used. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

open Corner

lemma edge_rays (s : ScaleData (U : Filter ι) P h K d 1 0) (hM : Fits M 1 0)
    (g : Corner.Pair w c v) :
    ∀ᶠ i in (U : Filter ι), let y := (physical c (h i) (P i) 0).1
      ClearRays b c y ∨ EdgeRays g y := by
  rcases scales s with ⟨γ,hγ,hg⟩|q
  · filter_upwards [(s.normalized_limit c hg).eventually (corner_boundary hM hγ g),
      corner_ends s hg g,s.represents g.scale] with i hi he hp
    dsimp only
    rw [← hp.2]
    exact Or.inr (hi hp.1 rfl he.1 he.2)
  exact (no_stops s q g.scale hM b).mono fun _ hi => Or.inl hi

lemma edge_open (g : Corner.Pair w c v) :
    ∀ᶠ x in 𝓝 Corner.tip, g.live x → (ClearRays b c x.1 ∨ EdgeRays g x.1) →
      (x.1.actual c).openTurn (g.Q x) := by
  filter_upwards [g.gates,g.margins] with x hi hh hx hr
  obtain ⟨h',hq,_⟩ := hi hx
  apply (h'.open_iff hq).mp
  apply h'.domain.mpr
  rcases hr with h|h
  · exact ⟨h.1.allowed h'.left.range.1 h'.left.range.1.le,
      h.2.allowed h'.right.range.1 h'.right.range.1.le⟩
  exact ⟨h.1.allowed h'.left.range.1 (mul_le_mul_of_nonneg_left (hh hx).1.le hx.1.le),
    h.2.allowed h'.right.range.1 (mul_le_mul_of_nonneg_left (hh hx).2.le hx.1.le)⟩

theorem escape_open (s : Escape (U : Filter ι) P h u 1 0)
    (hr : ∀ᶠ i in (U : Filter ι), Pick K d (P i))
    (hu : ∀ᶠ i in (U : Filter ι), (P i).regular (u i)) :
    ∀ᶠ i in (U : Filter ι), (P i).openTurn (u i) := by
  have t : ScaleData (U : Filter ι) P h K d 1 0 :=
    ⟨s.field,s.small,s.pos,s.tilt,s.force,hr⟩
  obtain ⟨M,hM,b,w,he⟩ := Corner.sectors 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  let X i := Escape.coord c h P i (Escape.clock h u i)
  have ht : Tendsto X (U : Filter ι) (𝓝 Corner.tip) :=
    (s.chart c).prodMk_nhds s.clock_limit
  have hh : ∀ᶠ i in (U : Filter ι), (X i).1.actual c = P i ∧ Equator.top c (X i) = u i ∧
      0 < (X i).1.m ∧ 0 < (X i).2 ∧ ((X i).1.actual c).regular (Equator.top c (X i)) := by
    filter_upwards [s.pos,s.endpoint,hu] with i hi hj hk
    have hf : (X i).1.actual c = P i := physical_field g.scale hi (P i) 0
    have he' : Equator.top c (X i) = u i := (Escape.level_eq P g.scale _ _).trans hj.2
    exact ⟨hf,he',div_pos hi g.scale,hj.1,by rwa [hf,he']⟩
  obtain ⟨Y,hy,hm⟩ := g.cover ht (hh.mono fun _ hi => hi.2.2)
  filter_upwards [hy.eventually (edge_open g),hm,hh,edge_rays t hM g]
    with i hi ⟨hl,hx,hq⟩ ⟨hf,he',_⟩ hp
  have ho := hi hl (by rw [hx];exact hp)
  rwa [hx,hf,hq,he'] at ho

theorem high_open (K d : ℝ) :
    ∀ᶠ x : Params × ℝ in 𝓝 0 ×ˢ atTop,
      Pick K d x.1 ∧ x.1.regular x.2 → x.1.openTurn x.2 := by
  apply by_ultra_on
  intro U hU hh
  have hp := tendsto_fst.mono_left hU
  have hu := tendsto_snd.mono_left hU
  have hr := hh.mono fun _ hi => hi.1
  have hq := hh.mono fun _ hi => hi.2
  rcases select hp hu (hr.mono fun _ hi => hi.toRow) hq with ⟨C,he⟩|he
  · rcases Window.select hp hu (he.and hq) with ⟨a,k,s⟩|⟨a,s⟩
    · exact interior s hr
    exact peak_open s hr hq
  exact escape_open he hr hq

end CrossZero.Realization
