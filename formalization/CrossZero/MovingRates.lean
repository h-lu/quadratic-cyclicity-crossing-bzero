module

public import CrossZero.SmoothSlope

@[expose] public section

/-! Preserve time while projecting along a given direction. The two
unknowns are the phase shift along that direction and a change in
logarithmic normal amplitude. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {R : P × E × ℝ → ℝ × ℝ}
  {Z : E → E} {φ : E × ℝ → E}

structure Rates (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) (φ : E × ℝ → E)
    (K : Set E) (n : ℕ) : Prop where
  speed : ∀ y ∈ K, ContDiffAt ℝ n R (0,y,0)
  direction : ∀ y ∈ K, ContDiffAt ℝ n Z y
  move : ∀ y ∈ K, ContDiffAt ℝ n φ (y,0)
  fixed : ∀ y ∈ K, φ (y,0) = y
  limit : ∀ y ∈ K, ∀ᶠ x in 𝓝 y, R (0,x,0) = (0,1)

def velocity (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) (x : P × E × ℝ) : P × E × ℝ :=
  (0,(R x).1 • Z x.2.1,-(R x).2*x.2.2)

abbrev Args (P E : Type) := (P × ℝ) × E × ℝ
abbrev Lift (P E : Type) := (P × ℝ) × (E × ℝ) × ℝ × ℝ

def raw (q : Args P E × ℝ) : P × E × ℝ :=
  (q.1.1.1,q.1.2.1,q.1.1.2*q.2)
def moved (φ : E × ℝ → E) (q : Args P E × ℝ) : P × E × ℝ :=
  (q.1.1.1,φ (q.1.2.1,q.2*q.1.2.2),0)

def jump (R : P × E × ℝ → ℝ × ℝ) (φ : E × ℝ → E) (q : Args P E × ℝ) : ℝ × ℝ :=
  ((R (moved φ q)).1 - (R (raw q)).1,(R (raw q)).2 - (R (moved φ q)).2)

def quotient (R : P × E × ℝ → ℝ × ℝ) (φ : E × ℝ → E) (q : Args P E × ℝ) : ℝ × ℝ :=
  (divide (fun r => (jump R φ r).1) q,divide (fun r => (jump R φ r).2) q)

def pack (q : Lift P E) : Args P E × ℝ := ((q.1,q.2.1.1,q.2.2.1),q.2.1.2)

def transport (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) (φ : E × ℝ → E)
    (q : Lift P E) : (E × ℝ) × ℝ × ℝ :=
  let r := R (raw (pack q))
  ((r.1 • Z q.2.1.1,-r.2*q.2.1.2),r.2 • q.2.2 + quotient R φ (pack q))

namespace Rates
variable (h : Rates R Z φ K (n+2)) {y : E} {m t : ℝ}
include h

def Good (R : P × E × ℝ → ℝ × ℝ) (φ : E × ℝ → E) (n : ℕ) (y : E) (s : ℝ) :=
  ContDiffAt ℝ n φ (y,s) ∧ ContDiffAt ℝ n R (0,φ (y,s),0) ∧ R (0,φ (y,s),0) = (0,1)

lemma good_zero (hy : y ∈ K) : Good R φ (n+2) y 0 := by
  unfold Good
  rw [h.fixed _ hy]
  exact ⟨h.move _ hy,h.speed _ hy,(h.limit _ hy).self_of_nhds⟩

lemma good_near (hy : y ∈ K) :
    ∀ᶠ q : ℝ × E in 𝓝 (0,y), Good R φ (n+2) q.2 q.1 := by
  have ht : Tendsto (fun q : ℝ × E => (q.2,q.1)) (𝓝 (0,y)) (𝓝 (y,0)) :=
    continuousAt_snd.prodMk continuousAt_fst
  have hu : Tendsto (fun q : ℝ × E => φ (q.2,q.1)) (𝓝 (0,y)) (𝓝 y) := by
    simpa [h.fixed _ hy,Function.comp_def] using (h.move _ hy).continuousAt.tendsto.comp ht
  have hv : Tendsto (fun q : ℝ × E => ((0:P),φ (q.2,q.1),(0:ℝ))) (𝓝 (0,y)) (𝓝 (0,y,0)) :=
    tendsto_const_nhds.prodMk_nhds (hu.prodMk_nhds tendsto_const_nhds)
  have hn (k : ℕ) : (k:ℕ∞ω) ≠ ↑(⊤ : ℕ∞) := by simp
  exact (ht.eventually ((h.move _ hy).eventually (hn _))).and
    ((hv.eventually ((h.speed _ hy).eventually (hn _))).and (hu.eventually (h.limit _ hy)))

lemma good_box (hk : IsCompact K) :
    ∃ ε > 0, ∀ y ∈ K, ∀ t m : ℝ, ‖t‖ ≤ 1 → ‖m‖ ≤ ε → Good R φ (n+2) y (t*m) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K, Good R φ (n+2) y t :=
    hk.eventually_forall_of_forall_eventually fun _ hy => h.good_near hy
  obtain ⟨ε,hε,hd⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,half_pos hε,fun y hy t m ht hm => hd ?_ y hy⟩
  rw [mem_ball,dist_zero_right,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (hm.trans_lt (half_lt_self hε))

lemma jump_smooth (hy : y ∈ K) (hg : Good R φ (n+2) y (t*m)) :
    ContDiffAt ℝ (n+2:ℕ) (jump R φ) (((0:P × ℝ),y,m),t) := by
  let q : Args P E × ℝ := ((0,y,m),t)
  have hr : ContDiffAt ℝ (n+2:ℕ) R (raw q) := by simpa [raw,q] using h.speed _ hy
  have hr' := hr.comp (f := raw) q (by unfold raw; fun_prop)
  have hp : ContDiffAt ℝ (n+2:ℕ) (fun z : Args P E × ℝ => φ (z.1.2.1,z.2*z.1.2.2)) q :=
    hg.1.comp (f := fun z : Args P E × ℝ => (z.1.2.1,z.2*z.1.2.2)) q (by fun_prop)
  have hm : ContDiffAt ℝ (n+2:ℕ) (moved φ) q :=
    contDiffAt_fst.fst.fst.prodMk (hp.prodMk contDiffAt_const)
  have hs := hg.2.1.comp (f := moved φ) q hm
  exact (hs.fst.sub hr'.fst).prodMk (hr'.snd.sub hs.snd)

lemma jump_zero (hy : y ∈ K) (hg : Good R φ (n+2) y (t*m)) :
    jump R φ (((0:P × ℝ),y,m),t) = 0 := by
  simp [jump,moved,raw,hg.2.2,(h.limit _ hy).self_of_nhds]

end Rates
end CrossZero.Fiber
