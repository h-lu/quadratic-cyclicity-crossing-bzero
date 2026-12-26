module

public import CrossZero.OrdinaryNumerator

@[expose] public section

/-! Restriction of the actual smooth data to a neighbourhood
on the whole zero-scale face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {M : ℝ} {v c a k T : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)} {p : Settings}

lemma Entrance.rebase {L : Family → ℝ} (e : Entrance b c v a k T L) :
    ∀ᶠ x in 𝓝 ((a,k),T), Entrance b c v x.1.1 x.1.2 x.2 L := by
  have ht : Tendsto lift (𝓝 ((a,k),T)) (𝓝 (atLimit a k,T)) :=
    (lift_c (r := 1)).continuous.tendsto _
  have hc : ContinuousAt (fun x : Triple => (x.1.2,x.2)) ((a,k),T) := by fun_prop
  filter_upwards [ht.eventually e.nearby,ht.eventually (eventually_eventually_nhds.mpr e.trajectory),
    eventually_eventually_nhds.mpr e.baseEq,hc.eventually e.reg.near] with x hx hy hz hr
  exact ⟨hr,hx.2.2.1,hz,hy⟩

def footData (x : Family) : Triple := ((x.1.a,x.1.k),x.2)

@[fun_prop] lemma footData_c {r : ℕ∞ω} : ContDiff ℝ r footData := by
  unfold footData Settings.a Settings.k;fun_prop

def comparison (f : Side w c v a k T) (g : Side w c v (-a) k T) (z : Zoom) :=
  g.finite (revZ z)-f.finite z

lemma Side.rebase (f : Side w c v p.a p.k T) :
    ∀ᶠ x : Family in 𝓝 (p,T), x.1.δ = 0 →
      f.finite (0,x) = potential x.1 (E x.1.k x.2) ∧
      f.reduced (0,x) = leading (x.1,foot x.1.a x.1.k x.2) ∧
      f.rate (zoom (0,x)) = cubic x.1.a x.1.k (foot x.1.a x.1.k x.2)/base x.1.k x.2 := by
  have ht : Tendsto footData (𝓝 (p,T)) (𝓝 ((p.a,p.k),T)) :=
    (footData_c (r := 1)).continuous.tendsto _
  filter_upwards [ht.eventually f.entrance.rebase] with x hx hd
  have h : Entrance b c v x.1.a x.1.k x.2 f.L := hx
  have hy : f.Y (0,x) = (0,x.1,foot x.1.a x.1.k x.2) := by
    rw [Y,zoom_zero hd,h.value]
  refine ⟨?_,?_,?_⟩
  · rw [finite,hy,w.finiteSlope_zero,← ordinaryValue_eq]
    simp [scaleD]
  · rw [reduced,hy,w.reduced_zero (Nat.succ_pos _)]
  · rw [rate,zoom_zero hd,h.slope,h.value]
    have hp := h.reg.foot_pos x.1.a
    field_simp

theorem zero_face (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ∀ᶠ x : Family in 𝓝 (p,T), x.1.δ = 0 →
      comparison f g (0,x) = D₀ x.1 (E x.1.k x.2) ∧
      numerator f g (0,x) = leadingN x.1 x.2 := by
  have ht : Tendsto swap (𝓝 (p,T)) (𝓝 (p.flip,T)) := (swap_c (r := 1)).continuous.tendsto _
  filter_upwards [f.rebase (p := p),ht.eventually (g.rebase (p := p.flip))] with x hf hg hd
  obtain ⟨h₁,h₂,h₃⟩ := hf hd
  obtain ⟨h₄,h₅,h₆⟩ := hg (by simp [swap,hd])
  have h4 : g.finite (0,swap x) = potential (swap x).1 (E (swap x).1.k x.2) := h₄
  have h5 : g.reduced (0,swap x) = leading (x.1.flip,foot (-x.1.a) x.1.k x.2) := h₅
  have h6 : g.rate (zoom (0,swap x)) = cubic (-x.1.a) x.1.k
    (foot (-x.1.a) x.1.k x.2)/base x.1.k x.2 := h₆
  rw [comparison,numerator,show revZ (0,x) = (0,swap x) from rfl,h₁,h₂,h₃,h4,h5,h6]
  refine ⟨rfl,?_⟩
  simp only [leadingN,scaleD,mul_zero]
  ring

end CrossZero.UpperArc
