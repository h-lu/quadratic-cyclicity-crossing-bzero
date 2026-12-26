module

public import CrossZero.CuspAction

@[expose] public section

/-! Coercivity of the true derivative even for a foot tending to zero.
The small parameter κ measures relative foot motion on the bottom scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}

variable {s κ : ℝ}

def actionD (W : Weight b (N+1)) (c v θ s : ℝ) (z : Zoom) :=
  let F := W.J c (scaleD c z) (fixedV v)
  paramD F θ (zoom z) + s*Saddle.lastD F (zoom z)

theorem coercive (h : Station W c v p.a p.k) (hd : p.δ = 0) (hy : 0 ≤ y) :
    ∃ A > 0, ∀ᶠ x : ℝ × ℝ × Zoom in 𝓝 (0,0,0,p,y), b.OpenPath c x.2.2 →
      ClearInlet W c v (zoom x.2.2) ∧ 0 < b.scaled c x.2.2 ∧
      ∀ s, x.2.2.1*s/x.2.2.2.2 = x.2.1 →
      A ≤ x.2.2.1*b.scaled c x.2.2*actionD W c v x.1 s x.2.2 := by
  obtain ⟨C,hC,hb⟩ := integral_margin b h.exit.scale hd hy
  let w : ℝ × ℝ × Zoom := (0,0,0,p,y)
  have ht : ContinuousAt (fun x : ℝ × ℝ × Zoom => (x.1,x.2.2)) w := by fun_prop
  have hh : ContinuousAt largeEntry (0,p,y) := by unfold largeEntry Settings.m;fun_prop
  have hl : -(C/2) < residue W c v 0 0 (0,p,y) := by
    simpa [residue] using neg_lt_zero.mpr (half_pos hC)
  refine ⟨C/2,half_pos hC,?_⟩
  filter_upwards [ht.eventually hb,(residue_c h hd hy).eventually (lt_mem_nhds hl),
    (continuous_snd.snd.tendsto w).eventually (station_open h hd hy),
    (continuous_snd.snd.tendsto w).eventually
      (hh.eventually (gt_mem_nhds (show largeEntry (0,p,y) < 1 by simp [largeEntry])))]
    with x hx hr hi hu ho
  have hf := hi ho
  refine ⟨hf,entry_scaled h.exit.scale ho hu,?_⟩
  intro s hs
  rw [actionD,partial_value hf h.exit.scale ho.1,hs]
  have he : C ≤ scaleD c x.2.2*x.2.2.1*b.scaled c x.2.2*costJet b c x.1 x.2.2 := hx ho
  linarith

def withFoot (Y : Foot → ℝ) (z : Zoom) : Zoom := (z.1,z.2.1,Y (zoom z))

def rel (Y : Foot → ℝ) (θ : ℝ) (z : Zoom) :=
  z.1*paramD Y θ (zoom z)/Y (zoom z)

def lowerJ (W : Weight b (N+1)) (c v d : ℝ) (Y : Foot → ℝ) (x : Foot) :=
  W.J c d (fixedV v) (x.1,Y x)

lemma lowerJ_deriv {Y : Foot → ℝ} (h : ClearInlet W c v (zoom (withFoot Y z)))
    (hY : DifferentiableAt ℝ Y (zoom z)) (θ : ℝ) :
    HasDerivAt (lowerJ W c v (scaleD c z) Y ∘ slide (zoom z) θ)
      (actionD W c v θ (paramD Y θ (zoom z)) (withFoot Y z)) 0 := by
  have hh := h.inlet.self_of_nhds.J_diff (scaleD c z) h.path
  have he : (Y ∘ slide (zoom z) θ) 0 = Y (zoom z) := by simp
  exact partial_comp (θ := θ) (p := (zoom z).1) (y := Y (zoom z)) hh he (partial_law hY θ)

end CrossZero.Cusp
