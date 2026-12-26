module

public import CrossZero.TripleCornerRise

@[expose] public section

/-! Final-interval comparison for escape in the three-cycle
rows. The logarithmic coefficient is taken only after fixing the
field, including when k vanishes exactly. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Corner
open Peak (atTime)
variable {g : Corner.Pair w c v}

lemma corner_tail (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1)
    (g : Corner.Pair w c v) (R : ℝ) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → (zoom z).1.a = 1 →
      Row (field c z) → 0 < g.ρ z → 0 < g.pl (edgeAt g z) →
      HighOpen (field c z) R → Late (field c z) R := by
  have ht := Corner.Pair.zoom_t hd hk ha
  have hx := ht.fst_nhds
  have he := edge_limit hd hk ha g
  have hs := ((field_limit c hd).eventually Params.eventually_revG).and
    (hx.eventually (g.ready.and g.e.eq))
  have hu := (edge_rate hd hk ha g).and (ht.eventually
    ((g.high (max R 4)).and (g.feasible.and g.gates)))
  filter_upwards [eventually_eventually_nhds.mpr hs,he.eventually (eventually_eventually_nhds.mpr hu),
    hx.eventually (g.e.smooth.eventually (by simp)),he.eventually (edge_cont hd hk ha g),
    corner_sign hd hk ha g]
    with z h₁ h₂ hl ⟨hb,hc⟩ hp hr hm ha' hrow hρ hpl ho
  have hn := hp hr hm ha' hrow hρ hpl
  have hv : ∀ᶠ y in 𝓝 (edgeAt g z), g.valid y →
      0 < deriv ((field c y).D 1) (g.Q (zoom y)) := by
    filter_upwards [h₂,hc.eventually (lt_mem_nhds hn)] with y hy hg h
    exact (hy.1 h).1 hg
  have hec : ContinuousAt g.e.edge (zoom z).1 := continuousAt_const.max hl.continuousAt
  have hj := corner_rising g hr hm h₁ hec hv
  let e := g.e.edge (zoom z).1
  have hw : ContinuousAt (atTime z) e := by unfold atTime;fun_prop
  have hve : Tendsto (atTime z) (𝓝[>] e) (𝓝 (edgeAt g z)) := hw.continuousWithinAt
  apply late_of_rate (q := g.level z) (A := g.num ∘ atTime z) (B := edgeB g ∘ atTime z)
    (hc.comp (x := e) (f := atTime z) hw) (hb.comp (x := e) (f := atTime z) hw) hn
  filter_upwards [hve.eventually h₂,hj,self_mem_nhdsWithin] with t ⟨h₃,hQ,hf,hg⟩ h' ht'
  have hy : g.live (zoom (atTime z t)) := ⟨hm,ht'⟩
  obtain ⟨hR,h4⟩ := max_lt_iff.mp (hQ hy)
  have hreg := (hg hy).2.1
  rw [actual_zoom] at hreg
  have hopen : (field c z).openTurn (g.level z t) := ho _ hR.le hreg
  exact ⟨hR,hopen,h' h4 (hf ht'),(h₃ ⟨⟨hr,hy⟩,hopen⟩).2⟩

abbrev alphaOf (P : ι → Params) := fun i => (P i).α

lemma corner_given (s : ScaleData F P (alphaOf P) K d 1 0)
    (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1) (g : Corner.Pair w c v)
    (hl : Tendsto Z F (𝓝 (0,q,0))) (hz : Peak.Represents F P (alphaOf P) c Z)
    (hp : ∀ᶠ i in F, 0 < g.ρ (Z i) ∧ 0 < g.pl (edgeAt g (Z i)))
    (ho : ∀ᶠ i in F, HighOpen (P i) R) : ∀ᶠ i in F, Late (P i) R := by
  filter_upwards [hl.eventually (corner_tail hd hk ha g R),hz,hz.laws g.scale s.positive,
    hp,s.pick,ho] with i hi he ⟨hr,hm,he',_⟩ hy hu hv
  have ha' : (zoom (Z i)).1.a = 1 := by
    rw [he.2]
    exact div_self hu.pos.ne'
  rw [← he'] at hu hv ⊢
  exact hi hr hm ha' hu.toRow hy.1 hy.2 hv

theorem corner_late (s : ScaleData (U : Filter ι) P (alphaOf P) K d 1 0)
    (ho : ∀ᶠ i in (U : Filter ι), HighOpen (P i) R) :
    ∀ᶠ i in (U : Filter ι), Late (P i) R := by
  obtain ⟨M,_,b,w,he⟩ := Corner.sectors 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  rcases scales s with ⟨γ,_,hg⟩|q
  · exact corner_given s rfl rfl rfl g (s.normalized_limit c hg) (s.represents g.scale)
      (corner_ends s hg g) ho
  have hl := s.remote_limit q c
  exact corner_given s rfl rfl rfl g hl (Peak.represents g.scale
    (q.positive.mono fun _ hi => hi.1)) (hl.eventually (remote_edge g)) ho

end CrossZero.Realization
