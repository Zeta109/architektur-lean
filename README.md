# Architektur: Lean-Dateien / Lean files

[![Bau](https://github.com/Zeta109/architektur-lean/actions/workflows/bau.yml/badge.svg)](https://github.com/Zeta109/architektur-lean/actions)

**Deutsch**

Rein mathematische Aussagen der Architektur als Lean-4-Dateien (mit Mathlib). Alle Aussagen sind dimensionslos. Keine Naturkonstante und keine klassische Größe geht ein.

Das Bau-Zeichen unter "Actions" zeigt den Stand der maschinellen Prüfung: grün = alle Dateien gebaut, rot = Fehler.

| Datei | Inhalt |
|---|---|
| `Architektur/Winkel.lean` | cos θ = −1/4, θ = arccos(−1/4); cos ϑ(w) = (w−2)/(w+3), bei w = 1 gleich −1/4; dϑ/dw bei w = 1 gleich −5/(4·√15) |
| `Architektur/Frequenz.lean` | λ = 2(1 − cos θ) = 5/2, ω = √λ = √10/2 |
| `Architektur/DieSechsunddreissig.lean` | 36 = 2²·3² = 6²; Spiegelung j ↔ 36 − j: 17 Paare und die feste 18; Eigenwerte λ_j = 4 sin²(πj/36) gleich für j und 36 − j; Nullmodus 0 |
| `Architektur/Spur.lean` | Σ_{j=1}^{N−1} 1/λ_j = (N² − 1)/12 mit λ_j = 4 sin²(πj/N); für N = 36: 1295/12 |
| `Architektur/Knoten.lean` | Sinus-Muster um s bleibt mit Halt unverändert (Knoten bei s und s + N/2), Kosinus-Muster verschiebt sich, Nullmodus ist mit Halt nicht mehr 0 |
| `Architektur/Einrasten.lean` | Ist der Zustand stationär, gilt Σ δ_i = κ·sin θ₀, also Σ δ_i ≤ κ |
| `Architektur/Relativitaet.lean` | Schub mit Schnelligkeit φ: Intervall t² − x² bleibt erhalten, Schübe addieren die Schnelligkeiten, Zeitdehnung t / cosh φ, cosh φ = 1/√(1 − v²) |
| `Architektur/RingWelle.lean` | Wellengleichung auf dem Ring: 4 sin²(ω/2) = s²·λ + μ² ergibt E² − q² = μ²; jede solche Welle ist ein Schub der Ruhewelle (μ, 0) |
| `Architektur/Form.lean` | Die Form x² − t²/κ bleibt unter dem Schub erhalten, ihre Nullrichtung ebenfalls; κ = 0 lässt die Zeit unverändert; dieselbe Form in der Kette: a² − 6ab + b² = (a − 3b)² − (2√2·b)², 3² − (2√2)² = 1 |

Bauen: `lake exe cache get` und danach `lake build`.

**English**

Purely mathematical statements of the architecture as Lean 4 files (with Mathlib). All statements are dimensionless. No natural constant and no classical quantity enters.

The build badge under "Actions" shows the state of the machine check: green = all files built, red = error.

Build: `lake exe cache get`, then `lake build`.
