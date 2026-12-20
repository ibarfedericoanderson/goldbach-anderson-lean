[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25323050.svg)](https://doi.org/10.5281/zenodo.25323050)

# goldbach-anderson-lean

Formalización en Lean 4 (Mathlib) de Ibar Federico Anderson.

Archivo principal: `Goldbach_All_Papers_17.lean`

Archivo unificado: `Goldbach_Unificado_Lean.lean` (2.564 líneas; módulos GoldbachAnderson, StechkinUniversal, CorpusAudit y SupportCert).

Compilado el 20/12/2026 en lean4web, Stable Release (Lean 4.37.1 con Mathlib): 152 mensajes, sin errores; todo depende a lo sumo de propext, Classical.choice y Quot.sound. Log: `compilacion_4.37.1.txt`.

SHA-256: `0d082382a6f3810468d1db616c8bad913773782ca71df3ae56c3d48e7dd8cba2`

Los archivos `Goldbach_All_Papers_17.lean` y el módulo SupportCert de 494 líneas se conservan sin cambios.

Módulos:
- `GoldbachAnderson`: núcleo formal.
- `StechkinUniversal`: desigualdad universal de tipo Stechkin.
- `CorpusAudit`: auditoría del corpus.
- `SupportCert`: certificados finitos del soporte de ocho intervalos.

Los enunciados no demostrados figuran como objetivos (`def ... : Prop`).
Este repositorio no afirma una demostración de la conjetura de Goldbach.
