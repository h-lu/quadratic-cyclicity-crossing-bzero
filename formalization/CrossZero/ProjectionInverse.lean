module

public import CrossZero.CompactInverse

@[expose] public section

/-! The triangular system and the original system are conjugate on a
common neighbourhood of the compact part of the zero section. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {R : P × E × ℝ → ℝ × ℝ}
  {Z : E → E} {φ : E × ℝ → E} {A : P × E × ℝ → ℝ × ℝ}

lemma InverseAt.pullback {F G : E → E} {x v w : E} (h : InverseAt F G (n+1) x)
    (hf : Jet F x v w) : Jet G (F x) w v := by
  have hd := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt (fun t => t) ((fderiv ℝ G (F x)).comp (fderiv ℝ F x)) x :=
    (hd.comp x hf.diff.hasFDerivAt).congr_of_eventuallyEq (h.left.mono fun _ e => e.symm)
  have he := congrArg (fun L : E →L[ℝ] E => L v) (hh.unique (hasFDerivAt_id _))
  change fderiv ℝ G (F x) (fderiv ℝ F x v) = v at he
  rw [hf.eq] at he
  exact ⟨hd.differentiableAt,he⟩

namespace Projection
variable (h : Projection R Z φ K (n+1) A)
include h

lemma fixed_plane {y : E} (hy : y ∈ K) :
    ∀ᶠ u in 𝓝 y, ∀ p : P, change φ A (p,u,0) = (p,u,0) := by
  filter_upwards [h.fixed _ hy] with u hu p
  simp [change,normal,project,h.on_base,hu]

lemma injective_derivative {y : E} (hy : y ∈ K) (v : P × E × ℝ)
    (he : fderiv ℝ (change φ A) (0,y,0) v = 0) : v = 0 := by
  let x := ((0:P),y,(0:ℝ))
  have hj : Jet (change φ A) x v 0 :=
    ⟨(h.chart _ hy).differentiableAt (by simp),he⟩
  have hi := Jet.identity x v
  have ha := Jet.of_has ((h.smooth.differentiable (by simp)) x).hasFDerivAt v
  have ht := (hi.snd.snd.mul ha.snd.exp).eq.symm.trans hj.snd.snd.eq
  have hv : v.2.2 = 0 := by simpa [x,h.on_base] using ht
  have hd : HasDerivAt (fun t : ℝ => x+t • v) 0 0 := by
    apply hj.line.congr_of_eventuallyEq
    have hc : Tendsto (fun t : ℝ => y+t • v.2.1) (𝓝 0) (𝓝 y) := by
      simpa using (show ContinuousAt (fun t : ℝ => y+t • v.2.1) 0 by fun_prop).tendsto
    filter_upwards [hc.eventually (h.fixed_plane hy)] with t ht
    have hw : x+t • v = (t • v.1,y+t • v.2.1,(0:ℝ)) := by
      simp [x,Prod.ext_iff,hv]
    rw [hw,ht]
  exact hi.line.unique hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem inverse (hk : IsCompact K) :
    ∃ G, ∀ y ∈ K, InverseAt (change φ A) G (n+1) ((0:P),y,0) := by
  let ι (y : E) := ((0:P),y,(0:ℝ))
  have hc : IsCompact (ι '' K) := hk.image (by unfold ι; fun_prop)
  have hf : InjOn (change φ A) (ι '' K) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact ((h.fixed_plane hx).self_of_nhds 0).symm.trans
      (he.trans ((h.fixed_plane hy).self_of_nhds 0))
  obtain ⟨G,hG⟩ := compact_inverse hc hf (n := n)
    (by rintro _ ⟨x,hx,rfl⟩; exact h.chart _ hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact h.injective_derivative hx)
  exact ⟨G,fun y hy => hG _ ⟨y,hy,rfl⟩⟩

end Projection
end CrossZero.Fiber
