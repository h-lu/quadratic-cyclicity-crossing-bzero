module

public import CrossZero.CuspMixed

@[expose] public section

/-! The linear coefficient of the time law at infinity is unchanged
by b and δ. It comes from the small root of the quadratic on the
equator and the vertical eigenvalue there. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

@[simp] lemma shift_a (p : Settings) (θ t : ℝ) : (shift p θ t).a = p.a := by
  simp [shift,direction,Settings.a]
@[simp] lemma shift_k (p : Settings) (θ t : ℝ) : (shift p θ t).k = p.k := by
  simp [shift,direction,Settings.k]
@[simp] lemma shift_C (p : Settings) (θ t c : ℝ) : C c (shift p θ t) = C c p := by
  simp [C,Peak.B]

def linearRate (h : Pair W c v) (x : Foot) := (x.2-h.e.τ x.1)*h.e.j h.r.g x

lemma linearRate_c (h : Pair W c v) : ContDiffAt ℝ 18 (linearRate h) tip :=
  (contDiffAt_snd.sub ((h.e.smooth.of_le (by norm_num)).comp tip
    (f := Prod.fst) contDiffAt_fst)).mul (h.e.j_c _)

lemma linearRate_face (h : Pair W c v) :
    ∀ᶠ p in 𝓝 origin, linearRate h (p,0) =
      h.r.g.curve (p,0)/(p.a-2*C c p*h.r.g.curve (p,0)) := by
  filter_upwards [h.e.factor] with p hp
  rw [linearRate,End.j]
  have he : (p.a-2*C c p*h.r.g.curve (p,0)) = h.r.g.decay (p,0) := by
    simp [Graph.decay,A]
  rw [he,← mul_div_assoc,← mul_assoc,← hp]
  rfl

def stable (g : Graph c) (p : Settings) :=
  let u := g.curve (p,0)
  C c p*u^2-p.a*u+p.k = 0 ∧ 0 < p.a-2*C c p*u

lemma stable_near (g : Graph c) : ∀ᶠ p in 𝓝 origin, stable g p := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ))) (𝓝 origin) (𝓝 tip) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hd := g.decay_c.continuous.tendsto tip
  rw [g.decay_tip] at hd
  filter_upwards [ht.eventually g.tangent,ht.eventually (hd.eventually
    (lt_mem_nhds zero_lt_one))] with p hp hh
  constructor
  · simpa [Corner.G,A,Corner.H,Equator.force] using hp.symm
  simpa [Graph.decay,A] using hh

lemma stable_eq {g : Graph c} (hp : stable g p) (hq : stable g (shift p θ t)) :
    g.curve (shift p θ t,0) = g.curve (p,0) := by
  simp only [stable,shift_C,shift_a,shift_k] at hp hq
  have hn : C c p*(g.curve (shift p θ t,0)+g.curve (p,0))-p.a < 0 := by
    linarith only [hp.2,hq.2]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (g.curve (shift p θ t,0)-g.curve (p,0))*
      (C c p*(g.curve (shift p θ t,0)+g.curve (p,0))-p.a) = 0 from ?_)).resolve_right hn.ne
  linear_combination hq.1 - hp.1

lemma fixed_linearRate (h : Pair W c v) : ∀ᶠ p in 𝓝 origin, ∀ θ,
    ∀ᶠ t in 𝓝 (0:ℝ), linearRate h (shift p θ t,0) = linearRate h (p,0) := by
  filter_upwards [eventually_eventually_nhds.mpr ((linearRate_face h).and (stable_near h.r.g))]
    with p hp θ
  have hh : Tendsto (shift p θ) (𝓝 0) (𝓝 p) := by
    simpa only [shift_zero] using (shift_cont (p := p) (θ := θ)).tendsto 0
  filter_upwards [hh.eventually hp] with t ht
  rw [ht.1,hp.self_of_nhds.1,shift_a,shift_C,stable_eq hp.self_of_nhds.2 ht.2]

end CrossZero.Cusp
