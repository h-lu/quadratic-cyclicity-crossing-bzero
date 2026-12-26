module

public import CrossZero.TriplePeakLate

@[expose] public section

/-! Apply the logarithmic bound at either lower scale, allowing
the saddle powers and the two entrance speeds to coalesce. -/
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
open Peak
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma peak_given (r : Ratios F Z u q 1 a)
    (f : Shot w c v q.a J) (g : Shot w c v (-q.a) J)
    (he : Represents F P h c Z) (hh : ∀ᶠ i in F, 0 < h i)
    (hz : ∀ᶠ i in F, (Z i).2.2 = 0)
    (hp : ∀ᶠ i in F, 0 < f.endpoint (Z i) ∧ 0 < g.endpoint (revZ (Z i)))
    (ho : ∀ᶠ i in F, HighOpen (P i) R) :
    ∀ᶠ i in F, Late (P i) R := by
  have hg := r.gapZ_limit f g
  have h₁ := mul_pos (one_pos : (0:ℝ) < 1) (add_pos (pos_pos q.a) (pos_pos (-q.a)))
  filter_upwards [r.lim.eventually (peak_tail r.drift r.force f g R),he.laws f.exit.scale hh,
    hz,hp,ho,hg.eventually (lt_mem_nhds h₁),r.positive] with i hi ⟨hr,hm,he',_⟩ hx hy hu hv hw
  rw [← he'] at hu ⊢
  exact hi hr hm hx hy.1 hy.2 ((div_pos_iff_of_pos_right hw).mp hv) hu

theorem peak_late (s : ScaleData (U : Filter ι) P h K d a (-1))
    (ho : ∀ᶠ i in (U : Filter ι), HighOpen (P i) R) :
    ∀ᶠ i in (U : Filter ι), Late (P i) R := by
  obtain ⟨M,_,b,w,he⟩ := Peak.pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hJ.exists
  rcases scales s with ⟨γ,_,hg⟩|q
  · have hn : Peak.family c h h P =ᶠ[(U : Filter ι)] normalized c h P := by
      filter_upwards [s.positive] with i hi
      simp only [normalized,fullZoom,Peak.family,Peak.scaleZ,mul_zero,div_self hi.ne']
    have hl := (s.normalized_limit c hg).congr' hn.symm
    have hm : Tendsto (fun i => h i/h i) (U : Filter ι) (𝓝 1) :=
      tendsto_const_nhds.congr' (s.positive.mono fun _ hi => (div_self hi.ne').symm)
    apply peak_given (ratios s c hl rfl rfl rfl hm) f g
      (represents f.exit.scale s.positive) s.positive (Eventually.of_forall fun _ => rfl) _ ho
    filter_upwards [peak_ends s hg f g,hn] with i hi h'
    rwa [h']
  have hl := s.remote_limit q c
  have hr := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp hl
  rw [rev_remote] at hr
  exact peak_given (ratios s c hl rfl rfl rfl q.ratio) f g
    (represents f.exit.scale (q.positive.mono fun _ hi => hi.1)) s.positive
    (Eventually.of_forall fun _ => rfl)
    ((hl.eventually (remote_end f)).and (hr.eventually (remote_end g))) ho

end CrossZero.Realization
