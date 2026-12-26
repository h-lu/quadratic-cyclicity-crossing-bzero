module

public import CrossZero.TriplePeakApply

@[expose] public section

/-! The corner clock has factors t and t−τ. Peel off only the
one at the physical edge, even when both vanish there. -/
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

def edgeB (g : Corner.Pair w c v) (z : Zoom) :=
  (z.2.2 - min 0 (g.e.τ (zoom z).1)) * g.e.j g.r.g (zoom z) * g.pl z * g.pr z * scaleD c z

lemma edge_factor (g : Corner.Pair w c v) (z : Zoom) :
    (z.2.2-g.e.edge (zoom z).1)*edgeB g z =
      g.m (zoom z)*g.pl z*g.pr z*scaleD c z := by
  simp only [edgeB,Corner.Pair.m,Corner.End.M,Corner.End.edge,show (zoom z).2 = z.2.2 from rfl]
  rcases le_total 0 (g.e.τ (zoom z).1) with h|h
  · rw [max_eq_right h,min_eq_left h]
    ring
  rw [max_eq_left h,min_eq_right h]
  ring

lemma edge_cont (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1)
    (g : Corner.Pair w c v) :
    ∀ᶠ z : Zoom in 𝓝 (0,q,0), ContinuousAt (edgeB g) z ∧ ContinuousAt g.num z := by
  have ht := Corner.Pair.zoom_t hd hk ha
  filter_upwards [ht.fst_nhds.eventually (g.e.smooth.eventually (by simp)),
    ht.eventually ((g.e.j_c g.r.g).eventually (by simp)),
    (g.pl_c hd hk ha).eventually (by simp),(g.pr_c hd hk ha).eventually (by simp),
    (g.ρ_c hd hk ha).eventually (by simp),(g.G_c hd hk ha).eventually (by simp),
    (g.H₁_c hd hk ha).eventually (by simp)] with z hx hj hl hr hp hg hh
  have hz := (zoom_c (s := 1)).continuous.continuousAt (x := z)
  constructor
  · exact ((((continuousAt_snd.snd.sub (continuousAt_const.min
      (hx.continuousAt.comp (f := fun z => (zoom z).1) hz.fst))).mul
      (hj.continuousAt.comp (f := zoom) hz)).mul hl.continuousAt).mul hr.continuousAt).mul
      (scaleD_c (s := 1) c).continuous.continuousAt
  rw [show g.num = fun x => -g.ρ x*g.G x+g.η x*g.H₁ x from funext g.decompose]
  exact (hp.continuousAt.neg.mul hg.continuousAt).add
    (g.η_c.continuous.continuousAt.mul hh.continuousAt)

lemma edge_rate (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1)
    (g : Corner.Pair w c v) :
    ∀ᶠ z : Zoom in 𝓝 (0,q,0), g.valid z →
      (0 < g.num z → 0 < deriv ((field c z).D 1) (g.Q (zoom z))) ∧
      0 < edgeB g z ∧
      deriv ((field c z).D 1 ∘ g.level z) z.2.2 * (z.2.2-g.e.edge (zoom z).1) *
        edgeB g z = -g.num z := by
  filter_upwards [g.key hd hk ha] with z hz hv
  obtain ⟨he,ht,hm,hl,hr⟩ := hz hv
  have h₀ := sub_pos.mpr hv.1.2.2
  have hc : 0 < scaleD c z := pow_pos (mul_pos g.scale hv.1.1) _
  have hp : 0 < edgeB g z :=
    pos_of_mul_pos_right ((edge_factor g z).trans_gt
      (mul_pos (mul_pos (mul_pos hm hl) hr) hc)) h₀.le
  have hq : DifferentiableAt ℝ (g.level z) z.2.2 := differentiableAt_of_deriv_ne_zero ht.ne
  have he' : deriv ((field c z).D 1) (g.level z z.2.2) =
      -1/(deriv (g.level z) z.2.2*g.m (zoom z)*g.pl z*g.pr z)/scaleD c z*g.num z := he
  refine ⟨fun hn => he.trans_gt (mul_pos ?_ hn),hp,?_⟩
  · exact div_pos (div_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos ht hm) hl) hr)) hc
  rw [deriv_comp z.2.2 (show DifferentiableAt ℝ ((field c z).D 1) (g.level z z.2.2)
        from (hv.2.D_smooth 1).here.differentiableAt (by simp)) hq,he',mul_assoc _ _ (edgeB g z),
    edge_factor]
  field_simp [ht.ne]

end CrossZero.Realization
