module

public import CrossZero.TripleCornerSign

@[expose] public section

/-! All regular turns above the cut have a live coordinate in
a prescribed interval. This also covers a positive moving edge,
without differentiating the inverse label at the edge. -/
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

def invQ (c : ℝ) (q : Settings) (Q : ℝ) := 1/(Q*(c*q.m)^2)

lemma invQ_c (hc : 0 < c) (hm : 0 < q.m) (hQ : 0 < Q) :
    ContinuousAt (fun p => invQ c p Q) q := by
  have ha := mul_pos hQ (sq_pos_of_pos (mul_pos hc hm))
  exact continuousAt_const.div (continuousAt_const.mul
    ((continuousAt_const.mul continuousAt_fst.fst).pow 2)) ha.ne'

lemma invQ_eq (hc : 0 < c) (hm : 0 < q.m) (Q : ℝ) :
    Equator.top c (q,invQ c q Q) = Q := by
  simp only [Equator.top,invQ,one_div,inv_inv]
  rw [mul_div_cancel_right₀ _ (sq_pos_of_pos (mul_pos hc hm)).ne']

lemma invQ_turn (hc : 0 < c) (hm : 0 < q.m) (t : ℝ) :
    invQ c q (Equator.top c (q,t)) = t := by
  rw [invQ,Equator.top,div_mul_cancel₀ _ (sq_pos_of_pos (mul_pos hc hm)).ne',one_div_one_div]

lemma corner_cover (g : Corner.Pair w c v) (h : Ready g.r g.d g.κ g.a q)
    (hm : 0 < q.m) (hs : StrictAntiOn (q.actual c).revG (Icc 0 (1/4)))
    (he : Corner.H c (q,g.e.τ q) = 0)
    (hl : l ∈ Ioo (g.e.edge q) g.κ)
    (hT : 4 < T) (ht : invQ c q T ∈ Ioo (g.e.edge q) g.a)
    (hv : g.r.tag g.d (q,invQ c q T) < g.κ*g.d.E (q,l))
    (hQ : T ≤ Q) (hr : (q.actual c).regular Q) :
    ∃ w ∈ Ioo (g.e.edge q) l, g.Q (q,w) = Q := by
  have hd := sq_pos_of_pos (mul_pos g.scale hm)
  have hp : 0 < invQ c q Q := one_div_pos.mpr (mul_pos hr.1 hd)
  have hu : invQ c q Q ≤ invQ c q T := one_div_le_one_div_of_le
    (mul_pos (by linarith : 0 < T) hd) (mul_le_mul_of_nonneg_right hQ hd.le)
  have hh : g.e.edge q < invQ c q Q := by
    by_contra! hn
    have h₀ := hp.trans_le hn
    have h₁ : T ≤ Equator.top c (q,g.e.edge q) := by
      apply (invQ_eq g.scale hm T).symm.trans_le
      exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le h₀ ht.1.le) hd.le
    have h₂ : Equator.top c (q,g.e.edge q) ≤ Q := by
      apply LE.le.trans _ (invQ_eq g.scale hm Q).le
      exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le hp hn) hd.le
    have h₃ := Params.high_negative hs (hT.le.trans h₁) h₂ hr.2
    have hv' := (Corner.regular g.scale hm h₀).mp
      ⟨(show 0 < T by linarith).trans_le h₁,h₃⟩
    have he' : g.e.edge q = g.e.τ q := max_eq_right ((lt_max_iff.mp h₀).resolve_left
      (lt_irrefl _)).le
    rw [he',he] at hv'
    exact lt_irrefl _ hv'
  have hq : invQ c q Q ∈ Ioo (g.e.edge q) g.a := ⟨hh,hu.trans_lt ht.2⟩
  obtain ⟨u,ha,hb,_⟩ := h.hit hq
  have h' := (h.solve ha).2
  have ht' : g.r.turn g.d g.κ g.a (q,u) = invQ c q Q := by
    rw [← invQ_turn g.scale hm (g.r.turn g.d g.κ g.a (q,u)),
      show Equator.top c (q,g.r.turn g.d g.κ g.a (q,u)) = Q from
        hb.trans (invQ_eq g.scale hm Q)]
  rw [ht'] at h'
  have hj := h.increasing.monotoneOn (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht) hu
  have hlt := h'.symm.trans_lt (hj.trans_lt hv)
  have hu' := lt_of_mul_lt_mul_left hlt g.hp.le
  have hlt' := h.inc.lt_iff_lt (Ioo_subset_Icc_self ha.1) (Ioo_subset_Icc_self hl)
  exact ⟨u,⟨ha.1.1,hlt'.mp hu'⟩,hb.trans (invQ_eq g.scale hm Q)⟩

end CrossZero.Realization
