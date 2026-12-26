// Run the private interpreter in this process so paths and quotes survive unchanged
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <wchar.h>

typedef int (__cdecl *python_main)(int, wchar_t **);

int wmain(int argc, wchar_t **argv)
{
    static wchar_t path[32768];
    DWORD length = GetModuleFileNameW(NULL, path, _countof(path));
    wchar_t *name;
    HMODULE python;
    python_main run;
    wchar_t **args;

    if (!length || length >= _countof(path))
        return EXIT_FAILURE;

    name = wcsrchr(path, L'\\');

    if (!name || wcscpy_s(name, _countof(path) - (name - path),
                          L"\\..\\internal\\python\\python3.dll"))
        return EXIT_FAILURE;

    python = LoadLibraryExW(path, NULL, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
    run = python ? (python_main)(void *)GetProcAddress(python, "Py_Main") : NULL;

    if (!run) {
        fwprintf(stderr, L"Cannot load embedded Python from %ls (Windows error %lu)\n", path, GetLastError());
        return EXIT_FAILURE;
    }

    args = calloc((size_t)argc + 4, sizeof(*args));

    if (!args)
        return EXIT_FAILURE;

    args[0] = argv[0];
    args[1] = L"-B";
    args[2] = L"-m";
    args[3] = L"build-rom";

    for (int i = 1; i < argc; ++i) {
        args[i + 3] = argv[i];
    }

    return run(argc + 3, args);
}
