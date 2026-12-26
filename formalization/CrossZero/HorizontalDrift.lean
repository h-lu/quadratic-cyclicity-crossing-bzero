module

public import CrossZero.HorizontalDomain

@[expose] public section

/-! The displacement of the graph landing is δ times a positive
smooth function. This assertion needs no root or passage hypothesis. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber Saddle
variable {c : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def Settings.withDrift (p : Settings) (d : ℝ) : Settings :=
  (p.1,p.2.1,p.g,d)

@[simp] lemma Settings.with_self (p : Settings) : p.withDrift p.δ = p := rfl

@[simp] lemma Settings.drift_eq (p : Settings) (d : ℝ) : (p.withDrift d).δ = d := rfl

@[fun_prop] lemma withDrift_c {r : ℕ∞ω} :
    ContDiff ℝ r (fun x : Settings × ℝ => x.1.withDrift x.2) := by
  unfold Settings.withDrift Settings.g
  fun_prop

def Chart.floorFactor (b : Chart K n) (c : ℝ) (p : Settings) :=
  divide (fun x : Settings × ℝ => b.floor c (x.1.withDrift x.2)) (p,p.δ)

def Chart.initialFactor (b : Chart K n) (c : ℝ) (p : Settings) :=
  c*gammaFactor b.A (c,ray p 1)*heightFactor (b.mark c (p,0))

namespace Exit
variable (e : Exit b c p)
include e

lemma with_zero : p.withDrift 0 = p := by
  simpa only [e.drift] using Settings.with_self p

lemma gamma_pos : 0 < gammaFactor b.A (c,ray p 1) := by
  have h := (norm_snd_le _).trans (b.coefficients.bound c (ray p 1))
  have h' := (abs_le.mp (show |(b.A (c,ray p 1)).2| ≤ 1/2 by simpa using h)).1
  simpa [gammaFactor,mix,BasePoint.χ,ray,e.center] using
    (show 0 < 1+(b.A (c,ray p 1)).2 by linarith)

lemma initial_pos : 0 < b.initialFactor c p := by
  rw [Chart.initialFactor,e.mark_base]
  exact mul_pos (mul_pos e.scale e.gamma_pos) (central_factor_pos e.sign)

lemma initial_c : ContDiffAt ℝ (n+1:ℕ) (b.initialFactor c) p := by
  have hh := central_factor_c e.sign n
  rw [← e.mark_base] at hh
  have hr : ContDiffAt ℝ (n+1:ℕ) (fun z => (c,ray z 1)) p :=
    contDiffAt_const.prodMk (ray_c (by rw [e.plus];norm_num))
  have hg := (gammaFactor_c b.coeff_c).contDiffAt.comp p
    (f := fun z => (c,ray z 1)) hr
  have ht := (hh.comp (f := b.mark c) (p,0) e.mark_c).comp p
    (f := fun z => (z,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
  exact (contDiffAt_const.mul hg).mul ht

lemma graph_q : ∀ᶠ z in 𝓝 p, (b.mark c (z,0)).2 = c*z.δ*gammaFactor b.A (c,ray z 1) := by
  have ht : ContinuousAt (fun z : Settings => z.m+1) p := by unfold Settings.m;fun_prop
  filter_upwards [e.graph,ht.eventually_ne (show p.m+1 ≠ 0 by rw [e.plus];norm_num)] with z hz hm
  change q (plane (b.back (c,ray z 1,0))) = _
  rw [hz,q_plane,graph_factor b.A _ (ray_physical z 1) hm]
  change c^3*z.δ*1^2*(z.m+1)*gammaFactor b.A (c,ray z 1)/(c^2*1*(z.m+1)) = _
  have hc := e.scale
  field_simp

lemma floor_bounds : ∀ᶠ z in 𝓝 p, (z.δ = 0 → b.floor c z = 0) ∧
    (0 ≤ z.δ → z.δ*b.initialFactor c z ≤ b.floor c z) := by
  have ht : ContinuousAt (fun z => (z,(0:ℝ))) p := by fun_prop
  filter_upwards [e.graph_q,ht.eventually e.flat_sign] with z hz hs
  rw [Chart.floor,Chart.finish,central_split,hz]
  constructor
  · intro h
    have hf : flat (b.mark c (z,0)).1.1 (b.mark c (z,0)).1.2 = 0 := hs.1 h
    rw [hf,h]
    ring
  · intro h
    have hf : 0 ≤ flat (b.mark c (z,0)).1.1 (b.mark c (z,0)).1.2 := hs.2 h
    unfold Chart.initialFactor
    linarith

lemma floor_split : ∀ᶠ z in 𝓝 p, b.floor c z = z.δ*b.floorFactor c z := by
  have ht : Tendsto (fun z => z.withDrift 0) (𝓝 p) (𝓝 p) := by
    simpa only [e.with_zero] using
      (show ContinuousAt (fun z : Settings => z.withDrift 0) p by
        unfold Settings.withDrift Settings.g;fun_prop).tendsto
  filter_upwards [ht.eventually e.floor_bounds] with z hz
  have h0 : b.floor c (z.withDrift 0) = 0 := hz.1 rfl
  have hd := divide_mul (fun x : Settings × ℝ => b.floor c (x.1.withDrift x.2)) (z,z.δ)
  simpa only [Settings.with_self,h0,_root_.sub_zero,Chart.floorFactor] using hd.symm

lemma floor_c : ContDiffAt ℝ (n+1:ℕ) (b.floor c) p :=
  e.finish_c.comp (f := fun z => (z,(0:ℝ))) p (contDiffAt_id.prodMk contDiffAt_const)

lemma factor_c (hn : 0 < n) : ContDiffAt ℝ n (b.floorFactor c) p := by
  cases n with
  | zero => omega
  | succ m =>
    let f := fun x : Settings × ℝ => b.floor c (x.1.withDrift x.2)
    have hh : ContDiffAt ℝ (m+2:ℕ) f (p,0) := by
      exact (show ContDiffAt ℝ (m+2:ℕ) (b.floor c) (p.withDrift 0) by
        rw [e.with_zero];exact e.floor_c).comp (p,0) (f := fun x : Settings × ℝ => x.1.withDrift x.2)
          withDrift_c.contDiffAt
    have hg : ContDiffAt ℝ (m+1:ℕ) (divide f) (p,p.δ) := by
      rw [e.drift];exact divide_smooth_zero hh
    exact hg.comp (f := fun z : Settings => (z,z.δ)) p (by unfold Settings.δ;fun_prop)

lemma factor_pos (hn : 0 < n) : 0 < b.floorFactor c p := by
  have ht : Tendsto (fun t => p.withDrift t) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [e.with_zero] using
      (show ContinuousAt (fun t => p.withDrift t) (0:ℝ) by
        unfold Settings.withDrift Settings.g;fun_prop).tendsto
  refine e.initial_pos.trans_le (le_of_tendsto_of_tendsto
    (e.initial_c.continuousAt.tendsto.comp ht) ((e.factor_c hn).continuousAt.tendsto.comp ht) ?_)
  filter_upwards [ht.eventually e.floor_bounds,ht.eventually e.floor_split,self_mem_nhdsWithin]
    with t hb he ht
  have h := hb.2 (le_of_lt ht)
  rw [he] at h
  exact le_of_mul_le_mul_left h ht

end Exit
end CrossZero.Horizontal
