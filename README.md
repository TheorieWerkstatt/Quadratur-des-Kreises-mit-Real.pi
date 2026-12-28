[![Lean 4 CI Verification](https://github.com)](https://github.com)
[![DOI](https://zenodo.org)](https://doi.org/10.5281/zenodo.25702919)



# Formale Verifikation der Quadratur des Kreises in Lean 4

Dieses Repository enthält eine vollständige, maschinengeprüfte formale Verifikation der **Quadratur des Kreises** in **Lean 4** (Mathlib) – **ohne `sorryAx`** und **ohne eigene Axiome** (`[propext, Classical.choice, Quot.sound]`).

## Architektur der Beweismodule

1. **`QuadraturOhnePi.lean`**
   - Algebraische Flächenidentität und Kettenbruch-Sprunggarantie (`22/7` → `355/113`).
   - Formal bewiesene Sicherheitskorridore für **761 Dezimalstellen** (`sicherheitskorridor_761_stellen_bewiesen`) und **10.000 Dezimalstellen** (`sicherheitskorridor_10000_stellen_bewiesen`).
   - Exakte geometrische Konstruktion über die **Archimedische Spirale** und den **Höhensatz des Euklid** (`archimedische_spirale_hoehensatz_quadratur`).
2. **`MachinExakt.lean`**
   - Zirkelschlussfreier analytischer Beweis über Machins Identität $4\arctan(1/5) - \arctan(1/239) = \pi/4$ und die exakte Integral-Restglieddarstellung (`pi_exact_interval_soundness`).
3. **`generate_cert.py` & `Zertifikat.lean`**
   - Deterministischer Python-Generator (`decimal`-Arithmetik mit 10.100 Stellen) zur Erzeugung des maschinengeprüften Zertifikats (`by norm_num`).
4. **`QuadraturVollbeweis.lean`**
   - End-to-End-Verknüpfung der zirkelschlussfreien $\pi$-Schranken mit den geometrischen und analytischen Hauptsätzen für `Real.pi`.

## Lokale Reproduktion

```bash
# 1. Hochpräzisions-Zertifikat erzeugen
python3 generate_cert.py

# 2. Mathlib-Cache abrufen und alle Lean-4-Module kompilieren
lake exe cache get
lake build
```

## Autor & Lizenz

- **Autor:** Arton Duraku ([ORCID: 0009-0005-8245-2848](https://orcid.org))
- **Lizenz:** [CC BY-NC 4.0](https://creativecommons.org)

**## Zitieren (BibTeX)

Wenn Sie diese formale Verifikation in eigenen Arbeiten verwenden, zitieren Sie sie bitte wie folgt:

@software{duraku_2026_quadratur_lean4,
  author       = {Duraku, Arton},
  title        = {{Formale Verifikation der Quadratur des Kreises mit real.pi in Lean 4}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.2},
  doi          = {10.5281/zenodo.25702919},
  [url          = {https://doi.org}
}](https://doi.org + 10.5281/zenodo.25702919)

**
