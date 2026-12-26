module

public import CrossZero.UpperRescale

@[expose] public section

/-! A smooth numerator for the derivative of the actual logarithmic
ratio. The value at scale zero uses only the limiting analytic data. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {K K' : Set BasePoint} {v c a k T r : ℝ} {p : Settings}
  {b : Chart K (n+1)} {b' : Chart K' (n+1)} {w : Weight b (N+1)} {u : Weight b' (N+1)}
  {z : Zoom}

def numerator (f : Side w c v a k T) (g : Side u c v (-a) k T) (z : Zoom) :=
  g.rate (zoom (revZ z))*f.reduced z - f.rate (zoom z)*g.reduced (revZ z)
  + scaleD c z * g.reduced (revZ z) * f.reduced z *
      (f.changeRate (zoom z)-g.changeRate (zoom (revZ z)))

lemma numerator_c (h : p.δ = 0) (f : Side w c v p.a p.k T) (g : Side u c v (-p.a) p.k T) :
    ContDiffAt ℝ n (numerator f g) (0,p,T) := by
  have hg : p.flip.δ = 0 := by simp [h]
  have hl := f.reduced_c h
  have hr := (g.reduced_c (p := p.flip) hg).comp (0,p,T) (f := revZ) revZ_c.contDiffAt
  have hu (q : Settings) (h' : q.δ = 0) {A : Set BasePoint} {b : Chart A (n+1)}
      {w : Weight b (N+1)} (j : Side w c v q.a q.k T) :
      ContDiffAt ℝ n (j.rate ∘ zoom) (0,q,T) ∧ ContDiffAt ℝ n (j.changeRate ∘ zoom) (0,q,T) := by
    have hi := j.rate_c
    have hk := j.changeRate_c
    rw [← zoom_zero h' T] at hi hk
    exact ⟨(hi.of_le (by simp)).comp _ zoom_c.contDiffAt,hk.comp _ zoom_c.contDiffAt⟩
  obtain ⟨hf,hf'⟩ := hu p h f
  obtain ⟨hi,hi'⟩ := hu p.flip hg g
  have hk := hi.comp (0,p,T) (f := revZ) revZ_c.contDiffAt
  have hk' := hi'.comp (0,p,T) (f := revZ) revZ_c.contDiffAt
  exact ((hk.mul hl).sub (hf.mul hr)).add
    ((((scaleD_c c).contDiffAt.mul hr).mul hl).mul (hf'.sub hk'))

def leadingN (p : Settings) (T : ℝ) :=
  let l := foot p.a p.k T
  let r := foot (-p.a) p.k T
  (cubic (-p.a) p.k r * leading (p,l) - cubic p.a p.k l * leading (p.flip,r))/base p.k T

lemma numerator0 (h : p.δ = 0) (f : Side w c v p.a p.k T) (g : Side u c v (-p.a) p.k T) :
    numerator f g (0,p,T) = leadingN p T := by
  have hg : p.flip.δ = 0 := by simp [h]
  have hh : g.reduced (0,p.flip,T) = leading (p.flip,foot (-p.a) p.k T) :=
    g.reduced0 (p := p.flip) hg
  rw [numerator,show revZ (0,p,T) = (0,p.flip,T) from rfl,
    f.reduced0 h,hh,zoom_zero h,zoom_zero hg]
  simp only [Settings.flip_a,Settings.flip_k,f.rate0,g.rate0,scaleD,leadingN,mul_zero]
  ring

namespace Both
variable {f : Side w c v a k T} {g : Side u c v (-a) k T}

lemma numerator_eq (h : Both f g (zoom z)) (hr : 0 < z.1) :
    deriv ((field c z).D (scaleD c z)) (heightQ c z) * (g.reduced (revZ z)*f.reduced z) =
      numerator f g z * (c*(zoom z).1.m)^2 := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  have h₁ := h.1.P_pos hd
  have h₂ := h.2.P_pos hd
  have he : g.reduced (revZ z) = g.P (scaleD c z) (swap (zoom z)) := by
    rw [g.P_eq (z := revZ z) hr (by rw [revZ_zoom];exact h.2),revZ_zoom]
    rfl
  rw [← actual_zoom,heightQ,(h.gradient hd).deriv,numerator,
    f.P_eq hr h.1,he,revZ_zoom,Side.gradient,Side.gradient]
  field_simp
  ring

lemma numerator_sign (h : Both f g (zoom z)) (hr : 0 < z.1) :
    ∃ d > 0, deriv ((field c z).D (scaleD c z)) (heightQ c z) = d*numerator f g z := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  have h₁ := h.1.P_pos hd
  have h₂ := h.2.P_pos hd
  have hp : 0 < g.reduced (revZ z)*f.reduced z := by
    rw [g.P_eq (z := revZ z) hr (by rw [revZ_zoom];exact h.2),revZ_zoom,f.P_eq hr h.1]
    exact mul_pos h₂ h₁
  have hm := mul_pos f.exit.scale h.1.good.valid.ready.ratio
  refine ⟨(c*(zoom z).1.m)^2/(g.reduced (revZ z)*f.reduced z),div_pos (pow_pos hm _) hp,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',h.numerator_eq hr,mul_comm]

end Both
end CrossZero.UpperArc
