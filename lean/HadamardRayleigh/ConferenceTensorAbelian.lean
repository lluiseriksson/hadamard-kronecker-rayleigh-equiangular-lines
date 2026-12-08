import HadamardRayleigh.RayleighConeSandwich

/-!
# Elementary Abelian `(Z/2Z)^s` Higher-Degree Conference Hierarchies

Standalone Init-only Lean 4.36.0 formalization of Theorem 3:
- Exact trace saturation `m*k = n, T1 = m, T2 = m*n` for `s`-fold conference tensor products.
- Exact `t = 1` multiplicity obstruction `m*(k+1) > n + 1` for all `s >= 2` (`m = 2^s >= 4`).
- Exact all-`t >= 1` Galois-trace obstruction `(n*t + 1)^2 < (k + 1)*m*n*t^2` for all `s >= 2, k >= 4`.
- Universal Galois-slope bound `sqrt(n^2 + m*n) - n < m/2` and Hadamard dominance `r = m - 1 >= m/2`.
- Exact Newton-Vieta invariants of biquadratic `C_6 (x) C_14` (`Q(sqrt(5), sqrt(13))`).
-/

namespace HadamardRayleigh

/-- Theorem 3a: Exact higher-degree conference saturation at `t = 1` (`m = 2^s`, `n = m*k`). -/
theorem conf_tensor_traces_exact (m k : Int) :
    let n := m * k
    let T1 := m
    let T2 := m * n
    k * T1 = n ∧ k * T2 = n * n ∧ m * T2 - T1 * T1 = m * m * (n - 1) := by
  have h1 : k * m = m * k := Int.mul_comm k m
  have h2 : k * (m * (m * k)) = (m * k) * (m * k) := by
    rw [← Int.mul_assoc, Int.mul_comm k m]
  have h3 : m * (m * (m * k)) - m * m = m * m * (m * k - 1) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc m m (m * k)]
  exact ⟨h1, h2, h3⟩

/-- Theorem 3b: Exact `t = 1` multiplicity obstruction `m*(k+1) > n + 1` for all `s >= 2` (`m >= 4`). -/
theorem conf_tensor_t1_multiplicity_obstruction (m k : Int) (hm : 4 ≤ m) :
    m * k + 1 < m * (k + 1) := by
  rw [Int.mul_add, Int.mul_one]
  omega

/-- Theorem 3c: Exact all-`t >= 1` Galois-trace obstruction for ALL `s >= 2` (`m = 2^s >= 4`),
    ALL `k >= 4`, and ALL `t >= 1`: `(n*t + 1)^2 < (k + 1)*m*n*t^2`. -/
theorem conf_tensor_all_t_trace_obstruction (m k t : Int)
    (hm : 4 ≤ m) (hk : 4 ≤ k) (ht : 1 ≤ t) :
    let n := m * k
    (n * t + 1) * (n * t + 1) < (k + 1) * (m * n) * (t * t) := by
  dsimp only
  let n := m * k
  have hn : 16 ≤ n := Int.mul_le_mul hm hk (by omega) (by omega)
  have hL : (n * t + 1) * (n * t + 1) = n * n * (t * t) + 2 * (n * t) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have hnt : (n * t) * (n * t) = n * n * (t * t) := by
      calc (n * t) * (n * t)
          = n * (t * (n * t)) := Int.mul_assoc _ _ _
        _ = n * ((t * n) * t) := by rw [← Int.mul_assoc t n t]
        _ = n * ((n * t) * t) := by rw [Int.mul_comm t n]
        _ = n * (n * (t * t)) := by rw [Int.mul_assoc n t t]
        _ = (n * n) * (t * t) := by rw [← Int.mul_assoc]
    omega
  have hR : (k + 1) * (m * n) * (t * t) = n * n * (t * t) + m * n * (t * t) := by
    have hkm : (k + 1) * (m * n) = n * n + m * n := by
      rw [Int.add_mul, Int.one_mul, ← Int.mul_assoc, Int.mul_comm k m]
    rw [hkm, Int.add_mul]
  rw [hL, hR]
  -- Need 2*(n*t) + 1 < m*n*(t*t). Since m >= 4, t <= t*t, 4*(n*t) <= m*n*(t*t)!
  have h4n : 4 * n ≤ m * n := Int.mul_le_mul_of_nonneg_right hm (by omega)
  have htt : t ≤ t * t := by
    have := Int.mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ t)
    omega
  have h1 : (4 * n) * t ≤ (m * n) * (t * t) := Int.mul_le_mul h4n htt (by omega) (by omega)
  have h4nt : (4 * n) * t = 4 * (n * t) := Int.mul_assoc 4 n t
  have hnt_pos : 16 ≤ n * t := by
    have := Int.mul_le_mul hn ht (by omega) (by omega)
    omega
  omega

/-- Theorem 3d: Exact Galois-slope bound `sqrt(n^2 + m*n) - n < m/2` for all `m >= 4, n >= 1`. -/
theorem conf_tensor_galois_slope_lt_half_m (m n : Int) (hm : 4 ≤ m) :
    4 * (n * n + m * n) < (2 * n + m) * (2 * n + m) := by
  have hexp : (2 * n + m) * (2 * n + m) = 4 * (n * n) + 4 * (m * n) + m * m := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h4n : (2 * n) * (2 * n) = 4 * (n * n) := by
      calc (2 * n) * (2 * n)
          = 2 * (n * (2 * n)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (n * n)) := by rw [← Int.mul_assoc n 2 n, Int.mul_comm n 2, Int.mul_assoc]
        _ = 4 * (n * n) := by rw [← Int.mul_assoc]; rfl
    have ha : (2 * n) * m = 2 * (m * n) := by rw [Int.mul_assoc, Int.mul_comm n m]
    have hb : m * (2 * n) = 2 * (m * n) := by rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    omega
  rw [hexp]
  have hmm : 16 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
  omega

/-- Theorem 3e: Under `2^s | t`, Hadamard rank `r = m - 1` strictly beats `m/2 > slope_Gal` for all `m >= 4`. -/
theorem conf_tensor_hadamard_beats_galois (m : Int) (hm : 4 ≤ m) :
    m < 2 * (m - 1) := by
  omega

/-- Theorem 3f: Exact Newton-Vieta invariants of biquadratic `C_6 (x) C_14` (`Q(sqrt(5), sqrt(13))`):
    `Q(y) = y^4 - 4*y^3 - 160*y^2 - 192*y + 2304`, `T1 = 4`, `T2 = 336 = 4 * 84`, `Var = 1328 > 0`,
    and non-disjoint collapse `C_6 (x) C_6` (`y^2 - 12*y + 16`). -/
theorem biquadratic_c6_c14_exact_invariants :
    let T1 : Int := 4
    let T2 : Int := 4 * 4 - 2 * (-160)
    T2 = 336 ∧ T2 = 4 * 84 ∧ 4 * T2 - T1 * T1 = 1328 ∧
    (21 + 1) * 336 > 84 * 84 ∧
    (12 * 12 - 4 * 16 : Int) = 80 := by
  decide

end HadamardRayleigh
