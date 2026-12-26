module

public import CrossZero.TripleRelative

@[expose] public section

/-! The true endpoint signs of the prescribed family, including
the vanishing left foot when the upper equilibrium escapes. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

theorem peak_ends (s : ScaleData F P h K d a (-1))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (f : Peak.Shot w c v a J) (g : Peak.Shot w c v (-a) J) :
    ∀ᶠ i in F, 0 < f.endpoint (normalized c h P i) ∧
      0 < g.endpoint (revZ (normalized c h P i)) := by
  have r := s.relative f.exit.scale hg
  filter_upwards [r.direct rfl (f.directL _ _),r.direct rfl (g.directR _ _)] with i hi hh
  rw [← normalized_eq c h P i]
  exact ⟨hi,hh⟩

open Corner.Pair

lemma Relative.corner_ends (r : Relative F Y (seed G 0)) (g : Corner.Pair w c v) :
    ∀ᶠ i in F, 0 < g.R₀ (Y i) ∧ (K₀ (Y i) < 0 → 0 < g.edgeValue (chartZ c (Y i))) := by
  have ht := r.affine rfl g.R_affine
  have he := r.affine rfl g.edge_affine
  have hk := (K₀_c (n := 1)).continuous.continuousAt.tendsto.comp r.lim
  rw [K₀0] at hk
  have hl := (leading₀_c c G 0).continuousAt.tendsto.comp r.lim
  rw [leading₀0] at hl
  have hv := hl.add (hk.neg.mul he)
  rw [neg_zero,zero_mul,add_zero] at hv
  filter_upwards [ht.eventually (lt_mem_nhds one_pos),hv.eventually (lt_mem_nhds one_pos),
    r.rad,r.gap,r.lim.eventually (g.R_rest G 0),r.lim.eventually (g.edge_rest G 0),
    r.lim.eventually (g.delta_formula G 0)] with i hi hp hr hq hu hh hd
  rw [hu hr,_root_.sub_zero] at hi
  refine ⟨(div_pos_iff_of_pos_right hq).mp hi,fun h => ?_⟩
  change 0 < leading₀ c (Y i) + -K₀ (Y i)*
    ((g.edgeDelta (Y i)-Pole.rest g.edgeDelta (Y i))/(Y i).1.1.2) at hp
  rw [hh hr h,_root_.sub_zero] at hp
  rw [hd,← div_pos_iff_of_pos_right hq,add_div,mul_div_cancel_left₀ _ hq.ne',mul_div_assoc]
  exact hp

lemma corner_ends (s : ScaleData F P h K d 1 0)
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (g : Corner.Pair w c v) :
    ∀ᶠ i in F, let z := normalized c h P i
      0 < g.ρ z ∧ 0 < g.pl (Peak.atTime z (g.e.edge (zoom z).1)) := by
  have r := s.relative g.scale hg
  rw [_root_.sub_zero] at r
  let Y := unpack c h P
  filter_upwards [r.corner_ends g,r.lim.eventually (g.signed γ 0),
    r.lim.eventually ((leading₀_c c γ 0).continuousAt.eventually
      (lt_mem_nhds ((leading₀0 c γ 0).trans_gt one_pos))),s.pick,s.positive]
    with i ⟨hi,hh⟩ ⟨he,hk⟩ hl hp hr
  dsimp only
  rw [← normalized_eq c h P i]
  refine ⟨hi,?_⟩
  rw [Corner.End.edge]
  change 0 < g.pl (Peak.atTime (chartZ c (Y i)) (max 0 (g.edgeTime (chartZ c (Y i)))))
  rcases lt_or_ge (K₀ (Y i)) 0 with hn|hn
  · have hτ : 0 < g.edgeTime (chartZ c (Y i)) :=
      pos_of_mul_pos_left (hk.symm.trans_gt (neg_pos.mpr hn)) he.le
    rw [max_eq_right hτ.le]
    exact hh hn
  have hτ : g.edgeTime (chartZ c (Y i)) ≤ 0 :=
    nonpos_of_mul_nonpos_left (hk.symm.trans_le (neg_nonpos.mpr hn)) he
  rw [max_eq_left hτ,g.begin_value]
  apply mul_pos _ hl
  rw [show chartZ c (Y i) = normalized c h P i from normalized_eq ..]
  have hn' : 0 ≤ (P i).k := not_lt.mp fun ht =>
    hn.not_gt (div_neg_of_neg_of_pos ht (sq_pos_of_pos hr))
  exact div_pos (hp.threshold hn').1 (sq_pos_of_pos hr)

end CrossZero.Realization
