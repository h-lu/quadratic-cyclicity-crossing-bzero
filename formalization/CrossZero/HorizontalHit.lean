module

public import CrossZero.HorizontalObstruction
public import CrossZero.JoinFlight

@[expose] public section

/-! Characterize genuine bottom hits from an entry point.
Values defined by extending the scalar formula are never used
to infer a hit in the presence of an obstruction. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Horizontal
open Fiber
variable {c r l v ε : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def allowed (b : Chart K n) (c : ℝ) (p : Settings) (l r : ℝ) :=
  ∀ u ∈ Icc l r, 0 < b.heightSpeed c p u

def landing (b : Chart K n) (c : ℝ) (p : Settings) (u w : ℝ) :=
  q (bottomHit ((p.actual c).field,b.read c p u w)).2

namespace Strip
variable (s : Strip b c p r ε)
include s

lemma necessary (hl : 0 < l) (hv : v ∈ Icc (-ε) ε)
    (hr : Reaches (p.actual c).field (b.read c p l v) Bottom) : allowed b c p l r := by
  obtain ⟨z,hz,hh,γ,hd,h0,he,_⟩ := hr
  by_contra h
  exact (s.blocked hl hv h hd h0 _ (right_mem_Icc.mpr hz.le)).ne (by rw [he,hh.1])

lemma hit (hl : 0 < l) (hlr : l < r) (hv : v ∈ Ioc (0:ℝ) ε)
    (hc : ∀ w ∈ Ioc (0:ℝ) ε, Clear (p.actual c).field (b.read c p r w))
    (hs : allowed b c p l r) :
    Reaches (p.actual c).field (b.read c p l v) Bottom ∧
    landing b c p l v = landing b c p r (b.amplitude c p l v r) := by
  obtain ⟨T,hT,γ,hd,h0,he,hn⟩ := s.passage hl hlr hv hs
  have hb := b.amplitude_bounds hv.1 hlr.le hs
    (fun u hu => lt_trans (by norm_num) (s.decay u ⟨hl.le.trans hu.1,hu.2⟩))
  have hh := (hc _ ⟨hb.1,hb.2.trans hv.2⟩).reaches.spec
  have hf : FirstHit (p.actual c).field (γ T) Bottom _ _ :=
    he.symm ▸ hh
  have h := Saddle.prepend_hit hT hd (fun s hs h => (hn _ hs).ne h.1) hf
  rw [h0] at h
  exact ⟨h.reaches,by simp only [landing,bottomHit,h.eq_hit,he]⟩

theorem hit_iff (hl : 0 < l) (hlr : l < r) (hv : v ∈ Ioc (0:ℝ) ε)
    (hc : ∀ w ∈ Ioc (0:ℝ) ε, Clear (p.actual c).field (b.read c p r w)) :
    Reaches (p.actual c).field (b.read c p l v) Bottom ↔ allowed b c p l r :=
  ⟨s.necessary hl ⟨(neg_nonpos.mpr s.width.le).trans hv.1.le,hv.2⟩,
    fun h => (s.hit hl hlr hv hc h).1⟩

end Strip
end CrossZero.Horizontal
