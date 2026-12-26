module

public import CrossZero.LargeDirection

@[expose] public section

/-! Pull back the bottom-domain restrictions to the two
actual shots of a finite high turn. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}
  {ι : Type*} {F : Filter ι} {z : ι → Zoom}

def ValidZ (c : ℝ) (z : Zoom) := 0 < z.1 ∧ 0 < z.2.1.m ∧ (field c z).passes (heightQ c z)

def PairZ (f : Side w c v a k T) (g : Side w c v (-a) k T) (z : Zoom) :=
  0 < z.1 ∧ 0 < z.2.1.m ∧ Both f g (zoom z)

def leftFoot (f : Side w c v a k T) (z : Zoom) := f.L (zoom z)
def rightFoot (g : Side w c v a k T) (z : Zoom) := g.L (swap (zoom z))

theorem pair_slow (a : ℝ) (h : Regular k T) (n N : ℕ) :
    ∃ M : ℝ, Fits M a k ∧ ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), b.Slow c ∧ ∀ᶠ v in 𝓝[>] (0:ℝ),
      Nonempty (Side w c v a k T) ∧ Nonempty (Side w c v (-a) k T) := by
  obtain ⟨M,hM,b,w,he⟩ := pair a h n N
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  exact ⟨M,hM,b,w,((b.slow hk).filter_mono nhdsWithin_le_nhds).and he⟩

lemma Side.near_weight (hd : p.δ = 0) (hs : b.Slow c) (f : Side w c v p.a p.k T) :
    w.Near c v f.ε p (foot p.a p.k T) :=
  w.near (Nat.succ_pos _) (Nat.succ_pos _) hd (f.entrance.reg.foot_pos p.a).le
    f.exit hs f.norm f.valid f.level.1

lemma limit_zoom (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) :
    Tendsto (fun i => zoom (z i)) F (𝓝 (atLimit p.a p.k,T)) := by
  rw [← zoom_zero hd]
  exact ((zoom_c (s := 1)).continuous.tendsto _).comp hz

lemma limit_swap (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) :
    Tendsto (fun i => swap (zoom (z i))) F (𝓝 (atLimit (-p.a) p.k,T)) := by
  rw [← swap_limit]
  exact ((swap_c (r := 1)).continuous.tendsto _).comp (limit_zoom hd hz)

lemma limit_left (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) :
    Tendsto (fun i => leftFoot f (z i)) F (𝓝 (foot p.a p.k T)) := by
  rw [← f.entrance.value]
  exact f.entrance.smooth.continuousAt.tendsto.comp (limit_zoom hd hz)

lemma limit_right (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (g : Side w c v (-p.a) p.k T) :
    Tendsto (fun i => rightFoot g (z i)) F (𝓝 (foot (-p.a) p.k T)) := by
  rw [← g.entrance.value]
  exact g.entrance.smooth.continuousAt.tendsto.comp (limit_swap hd hz)

lemma valid_pair (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) : ∀ᶠ i in F, PairZ f g (z i) := by
  filter_upwards [(limit_zoom hd hz).eventually (both_near f g),hv] with i hi hh
  obtain ⟨hr,hm,h⟩ := hh
  rw [← actual_zoom] at h
  exact ⟨hr,hm,(hi (mul_pos hr hm)).1.mp h⟩

lemma PairZ.paths {f : Side w c v a k T} {g : Side w c v (-a) k T} {y : Zoom}
    (h : PairZ f g y) :
    b.OpenPath c (y.1,y.2.1,leftFoot f y) ∧ b.OpenPath c (y.1,y.2.1.flip,rightFoot g y) := by
  obtain ⟨hr,hm,hl,hu⟩ := h
  refine ⟨⟨hr,hm,hl.good.sign,?_⟩,⟨hr,hm,hu.good.sign,?_⟩⟩
  · rw [largeEntry_eq];exact hl.openAt
  · rw [largeEntry_eq]
    have hx := hu.openAt
    rw [← revZ_zoom] at hx
    rw [rightFoot,← revZ_zoom]
    exact hx

end CrossZero.UpperArc
