#!/usr/bin/env python3
"""Propose the Phase-4 rename table from decls.tsv (scripts/Decls.lean).

Writes renames.tsv:  old_full  new_full  rule
Overrides are relative to the declaration's own namespace (old name minus its last
component); everything else falls back to the convention rules below.
"""
import re

rows = [l.rstrip('\n').split('\t') for l in open('decls.tsv')]
kinds = {r[0]: r[1] for r in rows}

# --- Hand-chosen names (key: old full name without `Choreff.`) ----------------------
O = {}
def ov(ns, pairs):
    for old, new in pairs.split():
        pass
def add(ns, mapping):
    for old, new in mapping.items():
        O[(ns + '.' if ns else '') + old] = (ns + '.' if ns else '') + new

# Main results
add('Choreo', {
  'thm_preservation': 'ChoreoStep.preservation',
  'thm_preservation_red': 'ChoreoRed.preservation_fill',
  'lem_preservationSmall': 'ChoreoRed.preservation',
  'thm_progress': 'TypedC.progress',
  'lem_progressEff': 'TypedC.progress_eff',
})
add('Network', {
  'procRed_preservation': 'ProcRed.preservation',
  'procStep_preservation': 'ProcStep.preservation',
})
add('', {
  'lem_proj_modularity': 'ProjChoreo.modularity',
  'lem_proj_modularity_HandlerInScope': 'ProjHandlerInScope.modularity',
  'lem_proj_modularity_HandlerOutOfScope': 'ProjHandlerOutOfScope.modularity',
  'gbisimH_weak_complete': 'weak_bisim_complete',
  'gbisimH_weak_sound': 'weak_bisim_sound',
  'deadlock_freedom_h': 'deadlock_freedom',
  'lem_existenceCommuteNF': 'exists_commuteNF',
  'lem_existenceNormalForm': 'exists_normalForm',
  'lem_normalForm_unique_decomp': 'NormalForm.unique_decomp',
  'lem_chorNextStepEff': 'Choreo.TypedC.next_step_eff',
  'lem_chorNextStep': 'Choreo.TypedC.next_step',
  'lem_proj_redex_to_redex': 'proj_redex_to_redex',
  'proj_ctx_lift_star_H': 'proj_ctx_lift_star_of_holeTyped',
  'proj_ctx_lift_step_H': 'proj_ctx_lift_step_of_holeTyped',
  'proj_WFDef_preservation': 'proj_wfProcDefs',
  'lem_proj_bot': 'ProjChoreo.eq_bot_iff',
  'lem_proj_bot_val': 'ProjVal.eq_bot_iff',
  'lem_proj_bot_typed': 'ProjChoreo.bot_of_not_mem',
  'lem_proj_bot_val_typed': 'ProjVal.bot_of_not_mem',
  'lem_MergeProc_typed': 'MergeProc.typed',
  # the remaining H-suffixed bisimulation names: every relation handles handlers now
  'GBisimH': 'GBisim', 'GRelH': 'GRelNd',
  'gbisimH_complete': 'gbisim_complete', 'gbisimH_sound': 'gbisim_sound',
  'gbisimH_normalize': 'gbisim_normalize', 'gbisimH_init': 'gbisim_init',
  'gbisimH_step_typed': 'gbisim_step_typed', 'gbisimH_recv_typed': 'gbisim_recv_typed',
  'grelH_init': 'grelNd_init', 'grelH_step': 'grelNd_step', 'grelH_normalize': 'grelNd_normalize',
  'g_soundness_h': 'g_soundness', 'g_soundness_rel_h': 'g_soundness_rel',
  'g_soundness_com_h': 'g_soundness_com', 'g_soundness_sel_h': 'g_soundness_sel',
  'g_soundness_tau_h': 'g_soundness_tau', 'g_selectCoherent_h': 'g_selectCoherent',
  'g_redex_label_h': 'g_redex_label',
})
add('Prophecy', {
  'net_completeness': 'completeness',
  'net_soundness': 'soundness',
})

# Inversion / weakening / substitution families -> dot notation on the typing judgment
for lang, J in (('Choreo', 'TypedC'), ('Network', 'TypedN')):
    for k, _, *_ in rows:
        short = k[len('Choreff.'):]
        if not short.startswith(lang + '.'):
            continue
        last = short[len(lang) + 1:]
        if '.' in last:
            continue
        m = re.match(r'^lem_inv_(\w+)$', last)
        if m:
            O[short] = f'{lang}.{J}.inv_{m.group(1)}'
add('Choreo', {
  'lem_weakening_choreo': 'TypedC.weaken', 'lem_weakening_val': 'TypedC.weaken_val',
  'lem_weakening_general': 'TypedC.weaken_general',
  'lem_pctx_extend': 'TypedC.mono_pctx', 'lem_pctx_narrow_val': 'TypedC.narrow_pctx_val',
  'lem_closed_typed_any_ctx': 'TypedC.closed_any_ctx', 'lem_typed_shiftfree': 'TypedC.shift_eq',
  'lem_varSub_choreo': 'TypedC.subst', 'lem_varSub_choreo_generalized': 'TypedC.subst_general',
  'lem_procsub_in_choreo': 'TypedC.substPNames',
  'lem_pn_in_pctx': 'TypedC.pn_subset_pctx', 'lem_pn_eq_val': 'TypedC.pnVal_eq_pnTy',
  'lem_typed_spineTight': 'TypedC.spineTight', 'lem_typed_tightC': 'TypedC.tightC',
  'lem_contextSub': 'TypedEC.fill_typed', 'lem_effectsToContexts': 'TypedC.decompose_fill',
  'lem_weakening_ctx': 'TypedEC.weaken', 'lem_weakening_ctx_general': 'TypedEC.weaken_general',
  'lem_handle_continuation_typed': 'TypedC.handle_continuation',
  'lem_effectErase_strong': 'TypedC.effectErase_strong', 'lem_effectErase_row': 'TypedC.effectErase_row',
  'lem_val_EffectFree': 'TypedC.val_effectFree',
  'TySub_mono': 'TySub.mono', 'TySub_self_ctx': 'TySub.self_ctx',
  'TySub_pnTy_right_subset': 'TySub.pnTy_right_subset',
  'EffRow_sub_mono': 'EffRow.Sub.mono', 'EffRow_sub_pnEffRow_right': 'EffRow.Sub.pnEffRow_right',
  'EffRow.sub': 'EffRow.Sub',
  'pnTy_dom': 'pnTyDom', 'pnTy_inner': 'pnTyInner',
})
add('Network', {
  'lem_weakening_general': 'TypedN.weaken_general', 'lem_weakening_val': 'TypedN.weaken_val',
  'lem_weakening_TypedEC': 'TypedEC.weaken', 'lem_weakening_TypedEC_general': 'TypedEC.weaken_general',
  'lem_pctx_extend': 'TypedN.mono_pctx', 'lem_typed_shiftfree_proc': 'TypedN.shift_eq',
  'lem_varSub_proc': 'TypedN.subst', 'lem_varSub_proc_generalized': 'TypedN.subst_general',
  'lem_varSub_TypedEC': 'TypedEC.subst', 'lem_procsub_in_proc': 'TypedN.substPNames',
  'lem_pn_in_pctx': 'TypedN.pn_subset_pctx',
  'lem_contextSub': 'TypedEC.fill_typed', 'lem_effectsToContexts': 'TypedN.decompose_fill',
  'lem_TypedEC_effRow': 'TypedEC.effRow', 'lem_val_EffectFree': 'TypedN.val_effectFree',
  'lem_TySub_bot_left': 'TySub.bot_left', 'lem_TySub_bot_right': 'TySub.bot_right',
  'lem_TySub_inv_arrow_left': 'TySub.inv_arrow_left', 'lem_TySub_pn_both': 'TySub.pn_both',
  'lem_TySub_substPNames': 'TySub.substPNames', 'lem_EffRow_sub_substPNames': 'EffRow.Sub.substPNames',
  'lem_pHandle_typed': 'TypedN.pHandle_continuation',
  'TySub_mono': 'TySub.mono', 'EffRow_sub_mono': 'EffRow.Sub.mono', 'EffRow.sub': 'EffRow.Sub',
  'ProcRed_shift': 'ProcRed.shift', 'ProcStep_shift': 'ProcStep.shift',
  'ProcRed_subst': 'ProcRed.subst', 'ProcStep_subst': 'ProcStep.subst',
  'NetStepSilent_Star': 'NetStepSilentStar',
})
add('Choreo', {'lem_TySub_substPNames': 'TySub.substPNames',
               'lem_TyEffNodup_substPNames': 'TyEffNodup.substPNames'})
add('', {'lem_shift_subst_recover_proc': 'shiftProc_substProc_cancel', 'lem_fv_proj_choreo_fwd': 'fv_proj_choreo_mem_pnTy'})
add('', {'normalForm': 'NormalForm', 'redexAt': 'RedexAt', 'commuteNF': 'CommuteNF'})

# --- Convention rules ----------------------------------------------------------------
def lower_first(s):
    return s[0].lower() + s[1:] if s and s[0].isupper() else s

def fix_last(last, kind):
    if kind == 'thm':
        last = re.sub(r'^(lem|thm)_', '', last)
        segs = last.split('_')
        # `Nd*`/`Ne*` predicates: `NdP_shift` -> namespace `NdP.shift` (handled below)
        return '_'.join(lower_first(s) if re.match(r'^[A-Z][a-z]', s) or re.match(r'^[A-Z]{2,}[a-z]', s) else s
                        for s in segs)
    return last

out = []
for n, k, mod, line, arg, res in rows:
    short = n[len('Choreff.'):]
    if short in O:
        new, rule = O[short], 'manual'
    else:
        ns, _, last = short.rpartition('.')
        m = re.match(r'^(N[de][PVHBF]|NdCtx)_(\w+)$', last)
        if m and k == 'thm':
            new, rule = (ns + '.' if ns else '') + m.group(1) + '.' + m.group(2), 'namespace'
        else:
            nl = fix_last(last, k)
            new, rule = ((ns + '.' if ns else '') + nl), 'convention'
    if new != short:
        out.append(('Choreff.' + short, 'Choreff.' + new, rule))

# a renamed type takes its namespace along (dot notation): `redexAt.mem_pn` -> `RedexAt.mem_pn`
type_ren = {o: nw for o, nw, _ in out if kinds.get(o) == 'type'}
mapped = {o: i for i, (o, _, _) in enumerate(out)}
for n, k, *_ in rows:
    for a, b in type_ren.items():
        if n.startswith(a + '.'):
            if n in mapped:
                o, nw, r = out[mapped[n]]
                if nw.startswith(a[len('Choreff.'):] .join(['Choreff.', '.']) ) or nw.startswith(a + '.'):
                    out[mapped[n]] = (o, b + nw[len(a):], r)
            else:
                out.append((n, b + n[len(a):], 'namespace'))
                mapped[n] = len(out) - 1

with open('renames_pass1.tsv', 'w') as f:
    for o, nw, r in sorted(out):
        f.write(f'{o}\t{nw}\t{r}\n')

# namespace moves (applied to every declaration in the namespace)
NS = [('Choreff.DF.', 'Choreff.Bisim.'),
      ('Choreff.SlackSoundness.', 'Choreff.Counterexamples.SlackSoundness.'),
      ('Choreff.Choreo.PnTightExamples.', 'Choreff.Counterexamples.PnTight.')]
done = {o for o, _, _ in out}
final = []
for o, nw, r in out:
    for a, b in NS:
        if nw.startswith(a):
            nw = b + nw[len(a):]
    final.append((o, nw, r))
for n, *_ in rows:
    if n in done:
        continue
    for a, b in NS:
        if n.startswith(a):
            final.append((n, b + n[len(a):], 'namespace'))

# clash checks
existing = {r[0] for r in rows}
news = [nw for _, nw, _ in final]
olds = {o for o, _, _ in final}
dups = {x for x in news if news.count(x) > 1}
clash = [nw for nw in news if nw in existing and nw not in olds]
with open('renames.tsv', 'w') as f:
    for o, nw, r in sorted(final):
        f.write(f'{o}\t{nw}\t{r}\n')
print(len(final), 'renames;', 'duplicates:', dups or '-', '; clashes with existing:', clash or '-')
