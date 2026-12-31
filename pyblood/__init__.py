import os

from py2many.language import LanguageSettings

from .inference import infer_blood_types
from .transpiler import (
    BloodNoneCompareRewriter,
    BloodStringJoinRewriter,
    BloodTranspiler,
)


def settings(args, env=os.environ):
    return LanguageSettings(
        BloodTranspiler(args.no_prologue),
        ".blood",
        "Blood",
        formatter=None,
        indent=None,
        rewriters=[BloodNoneCompareRewriter()],
        transformers=[infer_blood_types],
        post_rewriters=[BloodStringJoinRewriter()],
    )
